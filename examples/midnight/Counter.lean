-- Adapted from midnightntwrk/example-counter, contract/src/counter.compact
-- Copyright (C) Midnight Foundation
-- SPDX-License-Identifier: Apache-2.0
import Noctium.Frontend

open scoped Noctium

noctium_circuit incrementInputs where
end

noctium_contract «Counter» where
  counter round

  entry «increment» uses incrementInputs where
    increment round by 1
  end
end
