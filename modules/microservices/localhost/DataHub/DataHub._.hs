-- DataHub._.hs blueprint from step 1 DataHub.spec and step 2 DataHub.contract
-- declarations only · not compiled · excluded from build inputs
-- step 5 copies exports order and section comments one-to-one into DataHub.hs
-- no FFI: records db through append4 · files db as plain files · http through warp and wai
-- lead follower sync start and the http app live in DataHub.Sync which imports this module

module DataHub
  ( Port, mkPort, RawPort (..), RawLabel (..), CorporaId, mkCorporaId, RecordKey, mkRecordKey, ServiceName
  , FileHash, hashFile, mkFileHash, portNumber, corporaText, keyText, hashText, fileContent, bodyText, pageLimitValue
  , IpAddress (..), HostName (..), FolderPath (..), HeaderName, HttpMethod, StatusCode
  , UrlPath (..), Length, ByteCount, Sequence, Msec, PageLimit, mkPageLimit
  , RecordBody, RawBody (..), BodyRejection (..), mkRecordBody, FileBytes, mkFileBytes
  , RecordKind (..), Record (..), HubState (..), HubStateVar, HubError (..)
  , RawAfter (..), RawWait (..), SequenceQuery (..), HubRoute (..)
  , DataHubConstants (..), dataHubConstants, WireNames (..), wireNames, StoreLayout (..), storeLayout
  , parseAfter, parseWait, classifyRequest, callGuard, recordReadResult, fileReadResult, deleteResult
  , putRecord, fileRecord, tombstoneOf, validateFileWrite, liveFiles, errorStatus, encodeRecord, encodeState
  , HubStoreIO (..), openHubStore, readBodyCapped, bindLoopback
  ) where

import Control.Concurrent.STM (TVar)
import Data.Aeson (FromJSON, ToJSON)
import Data.ByteString (ByteString)
import qualified Data.ByteString.Lazy as Lazy
import Data.Map.Strict (Map)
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

-- label text from arguments path or header before validation
newtype RawLabel = RawLabel Text deriving (Eq, Show)

-- ValidCorporaId: the LhRegistry ValidLabel rule so the route can register · constructor hidden
newtype CorporaId = CorporaId Text deriving (Eq, Ord, Show)

-- ValidKey: ascii lowercase letters digits and inner hyphens within maxKeyLength · constructor hidden
newtype RecordKey = RecordKey Text deriving (Eq, Ord, Show)

type ServiceName = Text

-- lowercase hex sha256 of the file bytes · constructor hidden
newtype FileHash = FileHash Text deriving (Eq, Ord, Show)

newtype IpAddress = IpAddress Text deriving (Eq, Show)

newtype HostName = HostName Text deriving (Eq, Show)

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

-- records per page above zero · constructor hidden
newtype PageLimit = PageLimit Length deriving (Eq, Show)

-- utf-8 text within maxRecordBodyBytes · constructor hidden
newtype RecordBody = RecordBody Text deriving (Eq, Show)

-- request body bytes before validation
newtype RawBody = RawBody ByteString deriving (Eq, Show)

-- invalid utf-8 answers 400 · over maxRecordBodyBytes answers 413
data BodyRejection = InvalidText | BodyTooLarge deriving (Eq, Show)

-- at most maxFileBytes · constructor hidden
newtype FileBytes = FileBytes ByteString deriving (Eq, Show)

data RecordKind = Put | Tombstone deriving (Eq, Show)

data Record = Record
  { recordSequence :: Sequence, recordKey :: RecordKey, recordKind :: RecordKind
  , recordBody :: RecordBody, recordFileHash :: Maybe FileHash } deriving (Eq, Show)

-- {"sequence","key","kind","body","fileHash"} · the only record json schema · parsing validates through mkRecordKey and mkFileHash
instance ToJSON Record

instance FromJSON Record

data HubState = Empty | Syncing | Ready | Diverged deriving (Eq, Show)

type HubStateVar = TVar HubState

data HubError = BadKey | WrongCorpora | NotFound | ReadOnly | Gone | TooLarge deriving (Eq, Show)

-- after query value before validation
newtype RawAfter = RawAfter ByteString deriving (Eq, Show)

-- wait query value before validation
newtype RawWait = RawWait ByteString deriving (Eq, Show)

data SequenceQuery = AfterAbsent | AfterNumber Sequence | AfterInvalid deriving (Eq, Show)

-- contract calls · DELETE /files answers 405 · every other method or path answers 404
data HubRoute
  = PutRecord RawLabel | GetRecord RawLabel | DeleteRecord RawLabel | PutFile RawLabel | GetFile RawLabel
  | DeleteFile | Follow SequenceQuery Msec | GetState | UnknownRoute deriving (Eq, Show)

-- constants pinned by steps 1 and 2 · registry host and path pinned by the LhRegistry spec and contract
data DataHubConstants = DataHubConstants
  { serviceName :: ServiceName, loopbackAddress :: IpAddress, maxKeyLength, maxLabelLength :: Length
  , maxRecordBodyBytes, maxFileBytes :: ByteCount
  , recordsPath, filesPath, statePath, registrationsPath :: UrlPath, corporaHeader :: HeaderName
  , registryHost :: HostName }

-- maxLabelLength is the LhRegistry ValidLabel limit for corpora ids
-- datahub 127.0.0.1 63 63 1048576 10485760 /records /files /state /registrations X-Sapi4-Corpora registry.sapi4.localhost
dataHubConstants :: DataHubConstants

-- wire names from the step 2 contract shapes and http
data WireNames = WireNames
  { afterQuery, waitQuery, jsonContentType, bytesContentType :: ByteString
  , sequenceField, keyField, kindField, bodyField, fileHashField, stateField, checkField, recordsField, portField :: Text
  , putKind, tombstoneKind, emptyState, syncingState, readyState, divergedState, httpScheme :: Text }

-- after wait application/json application/octet-stream sequence key kind body fileHash state check records port put tombstone empty syncing ready diverged http://
wireNames :: WireNames

-- inside dataFolder · only openHubStore reads it
data StoreLayout = StoreLayout
  { journalFile, blobFolder, tempFolder :: FilePath, recordPrefix, latestPrefix, filePrefix :: Text }

-- records.append4 files files/tmp records/ latest/ files/ · a blob is files/<key>.<sha256> so two keys never share one
storeLayout :: StoreLayout

mkPort :: RawPort -> Maybe Port

mkCorporaId :: RawLabel -> Maybe CorporaId

mkRecordKey :: RawLabel -> Maybe RecordKey

hashFile :: FileBytes -> FileHash

-- exactly 64 lowercase hex digits
mkFileHash :: Text -> Maybe FileHash

-- read only accessors · values leave the hidden constructors only through these
portNumber :: Port -> Word16

corporaText :: CorporaId -> Text

keyText :: RecordKey -> Text

hashText :: FileHash -> Text

fileContent :: FileBytes -> ByteString

bodyText :: RecordBody -> Text

pageLimitValue :: PageLimit -> Length

mkPageLimit :: Length -> Maybe PageLimit

-- runs after readBodyCapped so an oversized body is TooLarge before it is decoded
mkRecordBody :: RawBody -> Either BodyRejection RecordBody

mkFileBytes :: RawBody -> Maybe FileBytes

-- absent · a decimal sequence · anything else is invalid and answers 400
parseAfter :: Maybe RawAfter -> SequenceQuery

-- a missing or invalid wait is 0
parseWait :: Maybe RawWait -> Msec

-- CallAtKey FollowCall StateCall and OtherCall shapes
classifyRequest :: HttpMethod -> UrlPath -> Maybe RawAfter -> Maybe RawWait -> HubRoute

-- <!security-check>the header stops mistakes between corpora not attacks since local programs are trusted
-- OwnCorporaOnly: exactly one corporaHeader with exactly this corpora id else WrongCorpora
callGuard :: CorporaId -> [RawLabel] -> Either HubError ()

-- RecordRead: missing answers NotFound · tombstone answers Gone
recordReadResult :: Maybe Record -> Either HubError Record

-- FileRead: missing or text only answers NotFound · tombstone answers Gone
fileReadResult :: Maybe Record -> Either HubError FileHash

-- DeleteWritesTombstone: only a live latest record can be deleted
deleteResult :: Maybe Record -> Either HubError ()

-- RecordWrite: text put without file · storing it erases the file of its key
putRecord :: RecordKey -> RecordBody -> Sequence -> Record

-- FileWriteWithRecord: put with empty body and the hash of the stored bytes
fileRecord :: RecordKey -> FileHash -> Sequence -> Record

-- tombstone with empty body and no file hash
tombstoneOf :: RecordKey -> Sequence -> Record

-- PutFileCall: a Content-Length over maxFileBytes is TooLarge before the key is checked or the body read
validateFileWrite :: RawLabel -> Maybe ByteCount -> Either HubError RecordKey

-- FilesMatchRecords: the hash of every key whose latest record is a put with a file
liveFiles :: [Record] -> Map RecordKey FileHash

-- ErrorStatus: 400 403 404 409 410 413
errorStatus :: HubError -> StatusCode

-- encode through the ToJSON Record instance
encodeRecord :: Record -> Lazy.ByteString

-- {"state": "empty" | "syncing" | "ready" | "diverged"}
encodeState :: HubState -> Lazy.ByteString

-- io.

-- records db in append4 · files db keeps latest bytes per key · file written and fsynced before its record commits
-- a crash leaves at most an orphan blob which openHubStore removes · erasing a file frees its disk space
data HubStoreIO = HubStoreIO
  { latestRecord :: RecordKey -> IO (Maybe Record)
  , recordsAfter :: Sequence -> PageLimit -> IO [Record]
  , recordCount :: IO Sequence
  , readHubFile :: RecordKey -> IO (Maybe FileBytes)
    -- RecordsAppendOnly: next sequence given inside the write transaction · a put also erases the file of its key
  , appendRecord :: (Sequence -> Record) -> IO Record
    -- FileWriteWithRecord: file and record together or not at all
  , writeFileWithRecord :: FileBytes -> (Sequence -> Record) -> IO Record
    -- DeleteWritesTombstone: deleteResult runs on the latest record inside the write lock so a second delete answers Gone
    -- then the tombstone and erasing only that key's file
  , eraseFileWithTombstone :: RecordKey -> (Maybe Record -> Either HubError (Sequence -> Record)) -> IO (Either HubError Record)
  , appendSynced :: [Record] -> IO ()
  , putSyncedFile :: RecordKey -> FileBytes -> IO ()
    -- returns once recordCount passes the sequence or the wait ends · woken by appends not by a timer
  , awaitRecordAfter :: Sequence -> Msec -> IO ()
  }

openHubStore :: FolderPath -> IO HubStoreIO

-- reads at most the limit plus one byte · TooLarge without reading the rest
readBodyCapped :: ByteCount -> Wai.Request -> IO (Either HubError RawBody)

-- <!security-check>listens only on loopback so other machines cannot reach the hub
bindLoopback :: IpAddress -> Port -> IO (Maybe Socket)
