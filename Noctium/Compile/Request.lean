import Noctium.ArtifactRole
import Noctium.Target

namespace Noctium.Compile

structure Request where
  profile : TargetProfile
  roles : List ArtifactRole := []
  rust : Bool := false
  typescript : Bool := false

def Request.emits (request : Request) (role : ArtifactRole) : Bool :=
  request.roles.isEmpty || request.roles.contains role

structure File where
  role : ArtifactRole
  path : String
  content : String

end Noctium.Compile
