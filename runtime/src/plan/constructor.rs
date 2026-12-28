use crate::expression::Expr;
use serde::Deserialize;
use serde_json::Value as Json;

#[derive(Clone, Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Constructor {
    pub parameters: Vec<Parameter>,
    pub initializers: Vec<Initializer>,
    #[serde(default, deserialize_with = "deserialize_present")]
    pub witness: Option<ConstructorWitness>,
    #[serde(default)]
    pub actions: Vec<ConstructorAction>,
    #[serde(default, rename = "mapInserts")]
    pub map_inserts: Vec<MapInsert>,
    #[serde(default, rename = "setInserts")]
    pub set_inserts: Vec<SetInsert>,
    #[serde(default, rename = "counterIncrements")]
    pub counter_increments: Vec<CounterIncrement>,
    #[serde(default, rename = "listPushes")]
    pub list_pushes: Vec<ListPush>,
}

/// An explicitly disclosed scalar from the compiler's standalone control plan.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ConstructorWitness {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: String,
    pub control: Json,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Parameter {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: String,
    #[serde(default, deserialize_with = "deserialize_present")]
    pub schema: Option<Json>,
    #[serde(default, deserialize_with = "deserialize_present")]
    pub projections: Option<Vec<Projection>>,
}

fn deserialize_present<'de, D, T>(deserializer: D) -> std::result::Result<Option<T>, D::Error>
where
    D: serde::Deserializer<'de>,
    T: Deserialize<'de>,
{
    T::deserialize(deserializer).map(Some)
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Projection {
    pub name: String,
    pub index: usize,
    #[serde(rename = "type")]
    pub ty: String,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Initializer {
    pub state: String,
    #[serde(rename = "type")]
    pub ty: String,
    pub value: InitialValue,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MapInsert {
    pub state: String,
    pub key: Expr,
    pub value: Expr,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "camelCase", deny_unknown_fields)]
pub enum RecordKeyMapValue {
    Scalar {
        #[serde(rename = "valueType")]
        value_type: String,
        expression: Expr,
    },
    Record {
        fields: Vec<Expr>,
    },
}

#[derive(Clone, Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "camelCase", deny_unknown_fields)]
pub enum ConstructorAction {
    Step {
        effect: ConstructorStep,
        #[serde(default)]
        guard: Option<Expr>,
    },
    MerkleInsert {
        state: String,
        hash: Expr,
        #[serde(default, deserialize_with = "deserialize_present")]
        index: Option<Expr>,
    },
    MapInsert {
        state: String,
        key: Expr,
        value: Expr,
        #[serde(default)]
        guard: Option<Expr>,
    },
    InitializeNestedMap {
        state: String,
        owner: Expr,
    },
    InsertNestedScalarMap {
        state: String,
        owner: Expr,
        key: Expr,
        #[serde(rename = "valueType")]
        value_type: String,
        value: Expr,
    },
    CounterIncrement {
        state: String,
        amount: Expr,
        #[serde(default)]
        guard: Option<Expr>,
    },
    InitializeCellFromCounter {
        state: String,
        counter: String,
    },
    InitializeCellFromMapMember {
        state: String,
        map: String,
        key: Expr,
    },
    InitializeRecordCell {
        state: String,
        fields: Vec<Expr>,
    },
    InsertRecordKeyMap {
        state: String,
        fields: Vec<Expr>,
        value: RecordKeyMapValue,
        #[serde(default)]
        guard: Option<Expr>,
    },
    PushRecordList {
        state: String,
        fields: Vec<Expr>,
        #[serde(default)]
        guard: Option<Expr>,
    },
    InsertRecordSet {
        state: String,
        fields: Vec<Expr>,
        #[serde(default)]
        guard: Option<Expr>,
    },
    InsertRecordMap {
        state: String,
        key: Expr,
        fields: Vec<Expr>,
        #[serde(default)]
        guard: Option<Expr>,
    },
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SetInsert {
    pub name: String,
    pub key: Expr,
    #[serde(default)]
    pub guard: Option<Expr>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CounterIncrement {
    pub state: String,
    pub amount: Expr,
    #[serde(default)]
    pub guard: Option<Expr>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ListPush {
    pub state: String,
    pub value: Expr,
    #[serde(default)]
    pub guard: Option<Expr>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "camelCase", deny_unknown_fields)]
pub enum InitialValue {
    ScalarExpression { expression: Expr },
    OpaqueStringParameter { name: String },
    OpaqueStringLiteral { value: String },
}

#[derive(Clone, Debug, Deserialize)]
#[serde(tag = "op", rename_all = "camelCase", deny_unknown_fields)]
pub enum ConstructorStep {
    Require {
        condition: Expr,
    },
    Read {
        state: String,
        destination: String,
    },
    Lookup {
        state: String,
        key: Expr,
        destination: String,
    },
    Member {
        state: String,
        key: Expr,
        destination: String,
    },
    Insert {
        state: String,
        key: Expr,
    },
    Remove {
        state: String,
        key: Expr,
    },
    Reset {
        state: String,
    },
    Decrement {
        state: String,
        amount: Expr,
    },
}
