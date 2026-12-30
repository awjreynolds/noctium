import examples.TwoPersonBlind.Contract

namespace TwoPersonBlind

def approve : Noctium.Entrypoint := TwoCodeRelease.entrypoints[0]'(by decide)

end TwoPersonBlind
