import MeteredCounterTokens

/-! The parser has to produce this file and the printer has to recover the
marked source tokens. An incorrect tree fails one of these two equations. -/
namespace MeteredCounter.Source.Literal
open HairyCairoSpec HairyCairoSpec.Contract
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def tree : FileC :=
[Contract.ItemC.trait
   [{ name := ["starknet", "interface"], args := [], trail := false }]
   false
   "IOtherContract"
   ([Contract.Generic.type "TContractState"], false)
   [Contract.Part.fn
      { tags := [],
        exported := false,
        name := "decrease_allowed",
        params := [{ tags := [],
                     exported := false,
                     how := Cairo.Passing.val,
                     name := "self$",
                     ty := Contract.TyC.snap
                             (Contract.TyC.path ["TContractState"] [] false) }],
        trail := false,
        out := some (Contract.TyC.path ["bool"] [] false) }
      none],
 Contract.ItemC.trait
   [{ name := ["starknet", "interface"], args := [], trail := false }]
   false
   "ICounterContract"
   ([Contract.Generic.type "TContractState"], false)
   [Contract.Part.fn
      { tags := [],
        exported := false,
        name := "increase_counter",
        params := [{ tags := [],
                     exported := false,
                     how := Cairo.Passing.ref,
                     name := "self$",
                     ty := Contract.TyC.path ["TContractState"] [] false },
                   { tags := [],
                     exported := false,
                     how := Cairo.Passing.val,
                     name := "amount",
                     ty := Contract.TyC.path ["u128"] [] false }],
        trail := false,
        out := none }
      none,
    Contract.Part.fn
      { tags := [],
        exported := false,
        name := "decrease_counter",
        params := [{ tags := [],
                     exported := false,
                     how := Cairo.Passing.ref,
                     name := "self$",
                     ty := Contract.TyC.path ["TContractState"] [] false },
                   { tags := [],
                     exported := false,
                     how := Cairo.Passing.val,
                     name := "amount",
                     ty := Contract.TyC.path ["u128"] [] false }],
        trail := false,
        out := none }
      none,
    Contract.Part.fn
      { tags := [],
        exported := false,
        name := "get_counter",
        params := [{ tags := [],
                     exported := false,
                     how := Cairo.Passing.val,
                     name := "self$",
                     ty := Contract.TyC.snap
                             (Contract.TyC.path ["TContractState"] [] false) }],
        trail := false,
        out := some (Contract.TyC.path ["u128"] [] false) }
      none],
 Contract.ItemC.struct
   [{ name := ["derive"], args := [["Drop"], ["starknet", "Event"]], trail := false }]
   false
   "OutOfScopeEvent"
   []
   false,
 Contract.ItemC.mod
   [{ name := ["starknet", "contract"], args := [], trail := false }]
   false
   "counter_contract"
   [Contract.ItemC.use [] false (Contract.Use.one ["starknet", "ContractAddress"] none),
    Contract.ItemC.use
      []
      false
      (Contract.Use.group
        ["starknet", "storage"]
        [Contract.Use.one ["StoragePointerReadAccess"] none,
         Contract.Use.one ["StoragePointerWriteAccess"] none]
        false),
    Contract.ItemC.use
      []
      false
      (Contract.Use.group
        ["super"]
        [Contract.Use.one ["IOtherContractDispatcher"] none,
         Contract.Use.one ["IOtherContractDispatcherTrait"] none,
         Contract.Use.one ["OutOfScopeEvent"] none]
        false),
    Contract.ItemC.component
      [("path", ["super", "test_component"]), ("storage", ["test_component_storage"]), ("event", ["ABC"])]
      false,
    Contract.ItemC.struct
      [{ name := ["storage"], args := [], trail := false }]
      false
      "Storage"
      [{ tags := [{ name := ["substorage"], args := [["v0"]], trail := false }],
         exported := false,
         how := Cairo.Passing.val,
         name := "test_component_storage",
         ty := Contract.TyC.path ["super", "test_component", "Storage"] [] false },
       { tags := [],
         exported := false,
         how := Cairo.Passing.val,
         name := "counter",
         ty := Contract.TyC.path ["u128"] [] false },
       { tags := [],
         exported := false,
         how := Cairo.Passing.val,
         name := "other_contract",
         ty := Contract.TyC.path ["IOtherContractDispatcher"] [] false }]
      true,
    Contract.ItemC.enum
      [{ name := ["event"], args := [], trail := false },
       { name := ["derive"], args := [["Drop"], ["starknet", "Event"]], trail := false }]
      false
      "Event"
      [([{ name := ["flat"], args := [], trail := false }],
        "ABC",
        some (Contract.TyC.path ["super", "test_component", "Event"] [] false)),
       ([], "CounterIncreased", some (Contract.TyC.path ["CounterIncreased"] [] false)),
       ([], "CounterDecreased", some (Contract.TyC.path ["CounterDecreased"] [] false)),
       ([], "OutOfScopeEvent", some (Contract.TyC.path ["OutOfScopeEvent"] [] false))]
      true,
    Contract.ItemC.struct
      [{ name := ["derive"], args := [["Drop"], ["starknet", "Event"]], trail := false }]
      false
      "CounterIncreased"
      [{ tags := [],
         exported := false,
         how := Cairo.Passing.val,
         name := "amount",
         ty := Contract.TyC.path ["u128"] [] false }]
      true,
    Contract.ItemC.struct
      [{ name := ["derive"], args := [["Drop"], ["starknet", "Event"]], trail := false }]
      false
      "CounterDecreased"
      [{ tags := [],
         exported := false,
         how := Cairo.Passing.val,
         name := "amount",
         ty := Contract.TyC.path ["u128"] [] false }]
      true,
    Contract.ItemC.fn
      { tags := [{ name := ["constructor"], args := [], trail := false }],
        exported := false,
        name := "constructor",
        params := [{ tags := [],
                     exported := false,
                     how := Cairo.Passing.ref,
                     name := "self$",
                     ty := Contract.TyC.path ["ContractState"] [] false },
                   { tags := [],
                     exported := false,
                     how := Cairo.Passing.val,
                     name := "initial_counter",
                     ty := Contract.TyC.path ["u128"] [] false },
                   { tags := [],
                     exported := false,
                     how := Cairo.Passing.val,
                     name := "other_contract_addr",
                     ty := Contract.TyC.path ["ContractAddress"] [] false }],
        trail := true,
        out := none }
      (Contract.Body.read
        [Cairo.Stmt.expr
           (Cairo.Ex.method
             (Cairo.Ex.field (Cairo.Ex.path ["self$"]) "counter")
             "write"
             [Cairo.Ex.path ["initial_counter"]]
             false)
           true,
         Cairo.Stmt.expr
           (Cairo.Ex.method
             (Cairo.Ex.field (Cairo.Ex.path ["self$"]) "other_contract")
             "write"
             [Cairo.Ex.struct
                "IOtherContractDispatcher"
                [Cairo.Init.full
                   "contract_address"
                   (Cairo.Ex.path ["other_contract_addr"])]
                false]
             false)
           true]),
    Contract.ItemC.impl
      [{ name := ["abi"], args := [["embed_v0"]], trail := false }]
      false
      "CounterContract"
      ([], false)
      (Contract.TyC.path
        ["super", "ICounterContract"]
        [Contract.TyC.path ["ContractState"] [] false]
        false)
      [Contract.Part.fn
         { tags := [],
           exported := false,
           name := "get_counter",
           params := [{ tags := [],
                        exported := false,
                        how := Cairo.Passing.val,
                        name := "self$",
                        ty := Contract.TyC.snap
                                (Contract.TyC.path ["ContractState"] [] false) }],
           trail := false,
           out := some (Contract.TyC.path ["u128"] [] false) }
         (some (Contract.Body.read
            [Cairo.Stmt.expr
               (Cairo.Ex.method
                 (Cairo.Ex.field (Cairo.Ex.path ["self$"]) "counter")
                 "read"
                 []
                 false)
               false])),
       Contract.Part.fn
         { tags := [],
           exported := false,
           name := "increase_counter",
           params := [{ tags := [],
                        exported := false,
                        how := Cairo.Passing.ref,
                        name := "self$",
                        ty := Contract.TyC.path ["ContractState"] [] false },
                      { tags := [],
                        exported := false,
                        how := Cairo.Passing.val,
                        name := "amount",
                        ty := Contract.TyC.path ["u128"] [] false }],
           trail := false,
           out := none }
         (some (Contract.Body.read
            [Cairo.Stmt.bind
               (Cairo.Pat.bind false "current")
               (Cairo.Ex.method
                 (Cairo.Ex.field (Cairo.Ex.path ["self$"]) "counter")
                 "read"
                 []
                 false),
             Cairo.Stmt.expr
               (Cairo.Ex.method
                 (Cairo.Ex.field (Cairo.Ex.path ["self$"]) "counter")
                 "write"
                 [Cairo.Ex.bin
                    "+"
                    (Cairo.Ex.path ["current"])
                    (Cairo.Ex.path ["amount"])]
                 false)
               true,
             Cairo.Stmt.expr
               (Cairo.Ex.method
                 (Cairo.Ex.path ["self$"])
                 "emit"
                 [Cairo.Ex.struct "CounterIncreased" [Cairo.Init.short "amount"] false]
                 false)
               true])),
       Contract.Part.fn
         { tags := [],
           exported := false,
           name := "decrease_counter",
           params := [{ tags := [],
                        exported := false,
                        how := Cairo.Passing.ref,
                        name := "self$",
                        ty := Contract.TyC.path ["ContractState"] [] false },
                      { tags := [],
                        exported := false,
                        how := Cairo.Passing.val,
                        name := "amount",
                        ty := Contract.TyC.path ["u128"] [] false }],
           trail := false,
           out := none }
         (some (Contract.Body.read
            [Cairo.Stmt.bind
               (Cairo.Pat.bind false "allowed")
               (Cairo.Ex.method
                 (Cairo.Ex.method
                   (Cairo.Ex.field (Cairo.Ex.path ["self$"]) "other_contract")
                   "read"
                   []
                   false)
                 "decrease_allowed"
                 []
                 false),
             Cairo.Stmt.expr
               (Cairo.Ex.when
                 (Cairo.Cond.test (Cairo.Ex.path ["allowed"]))
                 [Cairo.Stmt.bind
                    (Cairo.Pat.bind false "current")
                    (Cairo.Ex.method
                      (Cairo.Ex.field (Cairo.Ex.path ["self$"]) "counter")
                      "read"
                      []
                      false),
                  Cairo.Stmt.expr
                    (Cairo.Ex.method
                      (Cairo.Ex.field (Cairo.Ex.path ["self$"]) "counter")
                      "write"
                      [Cairo.Ex.bin
                         "-"
                         (Cairo.Ex.path ["current"])
                         (Cairo.Ex.path ["amount"])]
                      false)
                    true,
                  Cairo.Stmt.expr
                    (Cairo.Ex.method
                      (Cairo.Ex.path ["self$"])
                      "emit"
                      [Cairo.Ex.struct
                         "CounterDecreased"
                         [Cairo.Init.short "amount"]
                         false]
                      false)
                    true])
               false]))]],
 Contract.ItemC.mod
   [{ name := ["starknet", "component"], args := [], trail := false }]
   false
   "test_component"
   [Contract.ItemC.struct
      [{ name := ["storage"], args := [], trail := false }]
      true
      "Storage"
      [{ tags := [],
         exported := true,
         how := Cairo.Passing.val,
         name := "data",
         ty := Contract.TyC.path ["u32"] [] false }]
      true]]

theorem parsed : Contract.Parser.parse (tokens.map mark) = .ok tree := by rfl'
#print axioms parsed

theorem printed : tree.toks = some (tokens.map mark) := by rfl'
#print axioms printed
end MeteredCounter.Source.Literal
