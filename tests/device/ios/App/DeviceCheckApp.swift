import SwiftUI

/// Hosts the packaged SDK tests, because iOS runs unit tests on a phone only inside an app.
@main
struct DeviceCheckApp: App {
    var body: some Scene {
        WindowGroup {
            Text("Noctium device check\nKeep this phone unlocked.")
                .multilineTextAlignment(.center)
                .onAppear { UIApplication.shared.isIdleTimerDisabled = true }
        }
    }
}
