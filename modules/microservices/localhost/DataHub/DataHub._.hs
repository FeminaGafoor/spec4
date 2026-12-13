-- DataHub._.hs blueprint from step 1 spec and step 2 contract
-- declarations only · not compiled · excluded from build inputs
-- step 5 copies exports order and section comments one-to-one into DataHub.hs
-- no FFI: records db through append4 · files db as sha256 named files · http through warp wai and http-client

module DataHub
  ( Port, mkPort, RawPort (..), Label, mkLabel, RawLabel (..), CorporaId, ServiceName, RecordKey, FileName
  , IpAddress (..), HostName (..), PeerAddress (..), FolderPath (..), HeaderName, HttpMethod, StatusCode
  , UrlPath (..), Length, ByteCount, Sequence, Msec, RawAfter (..), PageLimit, mkPageLimit
  , RecordBody (..), RawBody (..), mkRecordBody, FileBytes, mkFileBytes
  , RecordKind (..), Record (..), HubState (..), HubStateVar, HubError (..), HubRoute (..)
  , DataHubConfig (..), DataHubSettings (..), DataHubConstants (..), dataHubConstants
  , parseStartArguments, startState, retryDelays, classifyRequest, callGuard, latestResult, putRecord, fileRecord, tombstoneOf
  , validateFileWrite, liveFileNames, errorStatus, encodeRecord, encodePage, encodeState, decodePage
  , registrationPath, encodeRegistration
  , HubStoreIO (..), openHubStore, DataHubIO (..), dataHubIO, syncFromPeer, hubApp, runDataHub
  ) where

import Control.Concurrent.STM (TVar)
import Data.ByteString (ByteString)
import qualified Data.ByteString.Lazy as Lazy
import Data.Text (Text)
import Data.Word (Word16)
import Network.HTTP.Types (Method, Status)
import qualified Network.HTTP.Types.Header as Header
import Network.Socket (Socket)
import qualified Network.Wai as Wai
import Numeric.Natural (Natural)

-- pure code.

-- tcp port · constructor hidden
newtype Port = Port Word16 deriving (Eq, Ord, Show)

-- port argument before validation
newtype RawPort = RawPort Text deriving (Eq, Show)

-- lowercase letters digits and inner hyphens within maxLabelLength · constructor hidden
newtype Label = Label Text deriving (Eq, Ord, Show)

-- label text from arguments path or header before validation
newtype RawLabel = RawLabel Text deriving (Eq, Show)

type CorporaId = Label

type ServiceName = Label

type RecordKey = Label

type FileName = Label

newtype IpAddress = IpAddress Text deriving (Eq, Show)

newtype HostName = HostName Text deriving (Eq, Show)

-- host:port of the peer hub
newtype PeerAddress = PeerAddress Text deriving (Eq, Show)

newtype FolderPath = FolderPath FilePath deriving (Eq, Show)

type HeaderName = Header.HeaderName

type HttpMethod = Method

type StatusCode = Status

-- decoded url path segments as wai pathInfo gives them
newtype UrlPath = UrlPath [Text] deriving (Eq, Show)

type Length = Natural

type ByteCount = Natural

type Sequence = Natural

type Msec = Natural

-- after query value before validation
newtype RawAfter = RawAfter ByteString deriving (Eq, Show)

-- records per sync page above zero · constructor hidden
newtype PageLimit = PageLimit Length deriving (Eq, Show)

newtype RecordBody = RecordBody Text deriving (Eq, Show)

-- request body bytes before validation
newtype RawBody = RawBody ByteString deriving (Eq, Show)

-- at most maxFileBytes · constructor hidden
newtype FileBytes = FileBytes ByteString deriving (Eq, Show)

data RecordKind = Put | Tombstone deriving (Eq, Show)

data Record = Record
  { recordSequence :: Sequence, recordKey :: RecordKey, recordKind :: RecordKind
  , recordBody :: RecordBody, recordFileName :: Maybe FileName } deriving (Eq, Show)

data HubState = Empty | Syncing | Ready deriving (Eq, Show)

type HubStateVar = TVar HubState

data HubError = BadKey | WrongCorpora | NotFound | TooLarge | NotReady deriving (Eq, Show)

-- contract calls · every other method or path answers 404
data HubRoute
  = PutRecord RawLabel | GetRecord RawLabel | DeleteRecord RawLabel | PutFile RawLabel | GetFile RawLabel
  | GetPage Sequence | GetState | UnknownRoute deriving (Eq, Show)

-- settings from the start arguments
data DataHubConfig = DataHubConfig
  { corporaId :: CorporaId, dataFolder :: FolderPath, hubPort :: Port, registryPort :: Port
  , syncPeer :: Maybe PeerAddress }

-- settings supplied by the implementation
newtype DataHubSettings = DataHubSettings { maxPageRecords :: PageLimit }

-- constants pinned by steps 1 and 2 · registry host and path pinned by the LhRegistry spec and contract
data DataHubConstants = DataHubConstants
  { serviceName :: ServiceName, loopbackAddress :: IpAddress, maxLabelLength :: Length, maxFileBytes :: ByteCount
  , maxRetryDelay :: Msec, firstRetryDelay :: Msec
  , recordsPath :: UrlPath, filesPath :: UrlPath, statePath :: UrlPath, corporaHeader :: HeaderName
  , registryHost :: HostName, registrationsPath :: UrlPath }

-- datahub 127.0.0.1 63 10485760 60000 1000 /records /files /state X-Sapi4-Corpora registry.sapi4.localhost /registrations
dataHubConstants :: DataHubConstants

-- wire names from the step 2 contract shapes and http
data WireNames = WireNames
  { afterQuery, jsonContentType, bytesContentType :: ByteString
  , sequenceField, keyField, kindField, bodyField, fileNameField, stateField, portField :: Text
  , putKind, tombstoneKind, emptyState, syncingState, readyState, httpScheme :: Text }

-- after application/json application/octet-stream sequence key kind body fileName state port put tombstone empty syncing ready http://
wireNames :: WireNames

-- inside dataFolder · only openHubStore reads it · pending team review
data StoreLayout = StoreLayout
  { journalFile, blobFolder, tempFolder :: FilePath, recordPrefix, latestPrefix, filePrefix :: Text }

-- records.append4 files files/tmp records/ latest/ files/
storeLayout :: StoreLayout

-- ValidLabel as runtime validation · raw text stays distinct from Label
mkLabel :: RawLabel -> Maybe Label

mkPort :: RawPort -> Maybe Port

mkPageLimit :: Length -> Maybe PageLimit

-- utf-8 text · invalid bytes have no contract status
mkRecordBody :: RawBody -> Maybe RecordBody

mkFileBytes :: RawBody -> Maybe FileBytes

-- StartArguments: CORPORA DATA_FOLDER HUB_PORT REGISTRY_PORT [PEER] · Nothing exits nonzero without listening
parseStartArguments :: [Text] -> Maybe DataHubConfig

-- SyncStateMoves from empty: syncing with a peer otherwise ready
startState :: Maybe PeerAddress -> HubState

-- StartFailures: firstRetryDelayMs then doubling capped at maxRetryDelayMs
retryDelays :: [Msec]

-- CallAtKey and SyncPageCall shapes
classifyRequest :: HttpMethod -> UrlPath -> Maybe RawAfter -> HubRoute

-- <!security-check>another corpora cannot read or change this one
-- CallGuard: wrongCorpora first then notReady for every call except GET /state
callGuard :: CorporaId -> HubState -> Maybe RawLabel -> HubRoute -> Either HubError ()

-- LatestRecordWins: missing or tombstone answers notFound
latestResult :: Maybe Record -> Either HubError Record

-- RecordWrite: put record without file · storing it erases the file of its key
putRecord :: RecordKey -> RecordBody -> Sequence -> Record

-- FileWriteWithRecord: put record with empty body pointing to the file of its key
fileRecord :: FileName -> Sequence -> Record

-- DeleteWritesTombstone: same key and fileName with empty body
tombstoneOf :: Record -> Sequence -> Record

-- PutFileCall: tooLarge before badKey
validateFileWrite :: RawLabel -> RawBody -> Either HubError (FileName, FileBytes)

-- SyncCatchesUp files: keys whose latest record is a put with a file
liveFileNames :: [Record] -> [FileName]

-- ErrorStatus: 400 403 404 413 503
errorStatus :: HubError -> StatusCode

-- {"sequence","key","kind","body","fileName"}
encodeRecord :: Record -> Lazy.ByteString

encodePage :: [Record] -> Lazy.ByteString

-- {"state": "empty" | "syncing" | "ready"}
encodeState :: HubState -> Lazy.ByteString

-- peer page validated into records · Nothing on any invalid field
decodePage :: Lazy.ByteString -> Maybe [Record]

-- RegistrationCall: registrationsPath/{corporaId}/datahub at the registry host
registrationPath :: CorporaId -> UrlPath

-- {"port": n}
encodeRegistration :: Port -> Lazy.ByteString

-- io.

-- records db in append4 · files db keeps latest bytes by sha256 · file written before its pointer commits
data HubStoreIO = HubStoreIO
  { latestRecord :: RecordKey -> IO (Maybe Record)
  , recordsAfter :: Sequence -> PageLimit -> IO [Record]
  , recordCount :: IO Sequence
  , readHubFile :: FileName -> IO (Maybe FileBytes)
    -- RecordsAppendOnly: next sequence given inside the write transaction · a put also erases the file of its key
  , appendRecord :: (Sequence -> Record) -> IO Record
    -- FileWriteWithRecord: file and record in one transaction
  , writeFileWithRecord :: FileBytes -> (Sequence -> Record) -> IO Record
    -- DeleteWritesTombstone: tombstone and file erase in one transaction
  , eraseFileWithTombstone :: (Sequence -> Record) -> IO Record
  , appendSynced :: [Record] -> IO ()
  , putSyncedFile :: FileName -> FileBytes -> IO ()
  }

openHubStore :: FolderPath -> IO HubStoreIO

data DataHubIO = DataHubIO
  { -- <!security-check>listens only on loopback so other machines cannot reach the hub
    bindLoopback :: IpAddress -> Port -> IO (Maybe Socket)
    -- RegistersAfterListening: PUT at registryHost through the registry port · False exits nonzero
  , registerRoute :: Port -> CorporaId -> ServiceName -> Port -> IO Bool
    -- <!security-check>sends own corporaHeader so a peer of another corpora answers 403
  , pullPage :: PeerAddress -> CorporaId -> Sequence -> IO (Maybe [Record])
  , pullFile :: PeerAddress -> CorporaId -> FileName -> IO (Maybe FileBytes)
  }

dataHubIO :: DataHubIO

-- SyncCatchesUp: pages after recordCount until empty then live files then ready
-- StartFailures: an unreachable peer keeps syncing and retries after retryDelays until ready
syncFromPeer :: DataHubIO -> HubStoreIO -> CorporaId -> PeerAddress -> HubStateVar -> IO ()

-- classify guard decide store · errors via errorStatus with an empty body
hubApp :: DataHubSettings -> CorporaId -> HubStoreIO -> HubStateVar -> Wai.Application

-- parse bind register then sync and serve · exits nonzero on bad arguments failed bind or refused registration
runDataHub :: DataHubIO -> DataHubSettings -> [Text] -> IO ()
