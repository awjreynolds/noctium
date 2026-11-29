# Decision briefs

Use a short, dependency-ordered brief for decisions with a shared, verified premise. This is Noctium's L-Plan trial. Keep the brief in the relevant Wayfinder parent, linked design, or maintainer chat. Use a single Wayfinder question when one disputed premise determines the rest.

Give each decision a stable ID and state the recommendation, its reason and evidence, and the material alternatives and trade-offs. List the earlier IDs it depends on. Put the smallest decision needed to unblock work first. Include a source location the maintainer should read when the code clarifies the choice.

Record each decision as proposed or explicitly accepted. Record the maintainer's accepted IDs and the revision or wording they accepted. A response on one ID gives authority for that ID only. Keep unread and unanswered IDs proposed. When an upstream answer changes, revisit the decisions that depend on it and ask for approval again if their recommendation changes. Preserve independent decisions.

Use explicit approval for architecture, security, and assurance decisions. Link delivery tickets to the decisions they need and keep their work gated until those decisions are accepted.

For the first coupled decision, record the number of review rounds and reopened decisions. Keep the brief when it makes the decision easier to review. Return to a single question when the premise needs investigation.
