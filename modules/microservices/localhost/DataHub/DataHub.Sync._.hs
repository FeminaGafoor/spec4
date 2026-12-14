-- DataHub.Sync._.hs blueprint from step 1 DataHub.Sync.spec and step 2 DataHub.Sync.contract
-- declarations only · not compiled · excluded from build inputs
-- step 5 copies exports order and section comments one-to-one into DataHub/Sync.hs
-- same split as the spec: one hub lives in DataHub · lead follower sync start and the http app live here

module DataHub.Sync
  ( PeerAddress (..), HubRole (..), FollowPage (..), PullFailure (..)
  , DataHubConfig (..), DataHubSettings (..), SyncConstants (..), syncConstants
  , parseStartArguments, roleOf, startState, retryDelays, waitLimit, writeGuard, followStep, nextState
  , encodeFollowPage, decodeFollowPage, registrationPath, encodeRegistration
  , DataHubSyncIO (..), dataHubSyncIO, followAnswer, followLead, hubApp, runDataHub
  ) where

import DataHub
import qualified Data.ByteString.Lazy as Lazy
import Data.Text (Text)
import qualified Network.Wai as Wai

-- pure code.

-- host:port of the local router address that reaches the lead
newtype PeerAddress = PeerAddress Text deriving (Eq, Show)

-- RoleFromPeer: no peer leads · a peer follows
data HubRole = Lead | Follower deriving (Eq, Show)

-- {"check": record | null, "records": [record, ...]}
data FollowPage = FollowPage { checkRecord :: Maybe Record, pageRecords :: [Record] } deriving (Eq, Show)

-- 403 or a page decodeFollowPage rejects is PeerRefused and the follower diverges
-- a connection error timeout 5xx or any other status is PeerUnreachable and is retried
data PullFailure = PeerUnreachable | PeerRefused deriving (Eq, Show)

-- settings from the start arguments
data DataHubConfig = DataHubConfig
  { corporaId :: CorporaId, dataFolder :: FolderPath, hubPort :: Port, registryPort :: Port
  , syncPeer :: Maybe PeerAddress }

-- settings supplied by the implementation
newtype DataHubSettings = DataHubSettings { maxPageRecords :: PageLimit }

-- constants pinned by the sync spec
data SyncConstants = SyncConstants { firstRetryDelay, maxRetryDelay, maxFollowWait :: Msec }

-- 1000 60000 10000
syncConstants :: SyncConstants

-- StartArguments: CORPORA DATA_FOLDER HUB_PORT REGISTRY_PORT [PEER] · ValidCorporaId and both ports parsed · Nothing exits nonzero without listening
parseStartArguments :: [Text] -> Maybe DataHubConfig

roleOf :: Maybe PeerAddress -> HubRole

-- SyncStateMoves from empty: a lead is ready at once · a follower syncs
startState :: HubRole -> HubState

-- StartFailures: firstRetryDelay then doubling capped at maxRetryDelay
retryDelays :: [Msec]

-- FollowAnswer: the asked wait capped at maxFollowWait
waitLimit :: Msec -> Msec

-- FollowerReadOnly: every PUT and DELETE at a follower answers ReadOnly
writeGuard :: HubRole -> HubRoute -> Either HubError ()

-- <!security-check>no other corpora data can arrive through sync
-- FollowStep: the check record equals the local last record · sequences continue the local count in a row
-- Nothing flags diverged and nothing is glued · keys are valid by decodeFollowPage
followStep :: Maybe Record -> Sequence -> FollowPage -> Maybe [Record]

-- a page shorter than the limit means caught up and ready · a full page keeps the state · diverged stays
nextState :: PageLimit -> HubState -> FollowPage -> HubState

encodeFollowPage :: FollowPage -> Lazy.ByteString

-- lead page validated into records with valid keys · Nothing on any invalid field
decodeFollowPage :: Lazy.ByteString -> Maybe FollowPage

-- RegistrationCall: registrationsPath/{corporaId}/datahub at the registry host
registrationPath :: CorporaId -> UrlPath

-- {"port": n}
encodeRegistration :: Port -> Lazy.ByteString

-- io.

data DataHubSyncIO = DataHubSyncIO
  { -- RegistersAfterListening: PUT at registryHost through the registry port · False exits nonzero
    registerRoute :: Port -> CorporaId -> Port -> IO Bool
    -- <!security-check>sends exactly its own corporaHeader so a lead of another corpora refuses
  , pullPage :: PeerAddress -> CorporaId -> Sequence -> Msec -> IO (Either PullFailure FollowPage)
  , pullFile :: PeerAddress -> CorporaId -> RecordKey -> IO (Either PullFailure FileBytes)
  }

dataHubSyncIO :: DataHubSyncIO

-- FollowAnswer: awaitRecordAfter then the record at the asked sequence as check and the next page
followAnswer :: HubStoreIO -> PageLimit -> Sequence -> Msec -> IO FollowPage

-- KeepsFollowing: long polls the lead until diverged · pulls files of new live records before appending them
-- a pulled file whose hash differs from its record adds the next pages with wait 0 to the batch
-- the batch is appended only once every live file in it matches its latest record
-- an unreachable lead is retried after retryDelays while reads keep being served · a refused pull diverges
followLead :: DataHubSyncIO -> HubStoreIO -> DataHubSettings -> CorporaId -> PeerAddress -> HubStateVar -> IO ()

-- classify then callGuard then writeGuard then decide and store · errors via errorStatus with an empty body
-- reads are answered from local data in every state
hubApp :: DataHubSettings -> CorporaId -> HubRole -> HubStoreIO -> HubStateVar -> Wai.Application

-- parse bind register then follow when a peer is given and serve · exits nonzero on bad arguments failed bind or refused registration
runDataHub :: DataHubSyncIO -> DataHubSettings -> [Text] -> IO ()
