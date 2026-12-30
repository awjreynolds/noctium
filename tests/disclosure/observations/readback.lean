import Noctium
open scoped Noctium

noctium_circuit amounts where
  private left : Native  private right : Native
  public active : Bool
  private who : Native
end

noctium_contract Readback where
  cell total : Native
  cell copy : Native
  map balances : Native => Native
  entry store uses amounts where
    write total := disclose(left)
    when active write total := disclose(right)
    read total as finalAmount
    write copy := finalAmount
  end
  entry accounts uses amounts where
    insert balances[disclose(who)] := disclose(left)
    size balances as count
    member balances[disclose(who)] as known
    when known read balances[disclose(who)] as after
    write copy := after
  end
end
