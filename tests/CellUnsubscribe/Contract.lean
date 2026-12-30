import Noctium

open scoped Noctium

noctium_circuit unsubscribeInputs where
end

noctium_contract MailPrefs where
  cell promotions : Bool
  cell deliveries : Bool
  constructor() where
    initialize promotions := true
    initialize deliveries := true
  end
  entry unsubscribe uses unsubscribeInputs where
    read promotions as enabled
    assert eq(enabled, true), "already unsubscribed"
    write promotions := false
  end
end
