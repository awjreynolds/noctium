use crate::parse_private_config;

#[test]
fn rejects_duplicate_decoded_config_map_names() {
    let cases: &[&[u8]] = &[
        br#"{"inputs":{"left":"1","left":"2"},"state":{}}"#,
        br#"{"inputs":{},"state":{"total":"0","\u0074otal":"1"}}"#,
        br#"{"inputs":{},"state":{},"negativeCases":[{"name":"retry","inputs":{"left":"1","\u006ceft":"2"}}]}"#,
        br#"{"inputs":{"SECRET_KEY":"SECRET_VALUE","SECRET_KEY":"SECRET_VALUE"},"state":{}}"#,
    ];
    for bytes in cases {
        let error = parse_private_config(bytes)
            .err()
            .expect("a duplicate member must fail before preparation");
        let diagnostic = format!("{error:?}");
        assert!(diagnostic.starts_with("invalid private configuration (line 1, column "));
        assert!(!diagnostic.contains("SECRET_KEY"));
        assert!(!diagnostic.contains("SECRET_VALUE"));
        assert!(!diagnostic.contains("duplicate configuration member"));
        assert_eq!(error.chain().count(), 1);
    }
}

#[test]
fn accepts_unique_names_in_any_order() {
    let config = parse_private_config(
        br#"{"inputs":{"right":"2","expected":"3","\u006ceft":"1"},"state":{"total":"0"}}"#,
    )
    .unwrap();
    assert_eq!(
        config.inputs.keys().map(String::as_str).collect::<Vec<_>>(),
        ["expected", "left", "right"]
    );
    assert_eq!(config.inputs["left"].as_str(), Some("1"));
    assert_eq!(config.state["total"].as_str(), Some("0"));
    assert!(config.negative_cases.is_empty());
}
