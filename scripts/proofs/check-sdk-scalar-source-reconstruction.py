"""Replay the five ScalarWitness source reconstruction theorems in a fresh kernel."""

from pathlib import Path
import runpy
import sys

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
PARTS = runpy.run_path(str(Path(__file__).with_name("divided_inputs.py")))
MODEL = VERIFIER["MODEL"]
SCOPE = "scalar-source-reconstruction"
OPERATION = "TypedWitness.ScalarWitness.claim"
FRAME = "contracts/WitnessSource.lean"
SOURCE = "proofs/SDKScalarSourceReconstruction.lean"
SOURCE_SHA256 = "18facc5af5add5a7c5f2e61c3d4af7e294d73d06cf53d2df74c23919bc1c724e"
DRIVER = "scripts/proofs/SDKScalarSourceReconstruction.lean"
RETAINED = "docs/development/sdk-scalar-source-reconstruction.json"
REPORT = "6a005564ffef9cebedb3af97d43e7394b811de2bb634b41be22ef3173369af95"
PROOFS = "db95e022f0f9e855e6c2bae10c16305242a7dd52d90e1f840ef74e5361684bd2"
SUPPORT = {
    DRIVER: "2fa614b99e84dee0a49a4cbb7749ebbcd3e4d795f5c4fa600160d9921d34db4e",
    "Noctium/Frontend/Core.lean":
        "42a991b2ab12421a1f6b0471f9dd63933ac0d588025991d15b6fe3d4534cd4d2",
    "Noctium/Frontend/Core/CallArguments.lean":
        "05de138f2034aa79df95addc2cfc6e13d440e7496b58f67f6d0de536dc8a05ef",
    "Noctium/Frontend/Core/Documentation.lean":
        "f4a8bb465ddafef5235bdce4b660c794d6da968ab7bda5f181dff478c1a0e62b",
    "Noctium/Frontend/Core/Expression/Aggregates.lean":
        "4b5d729b118d83fdf4ef0b58a49c4ed9c93bf7481523cab5f4b38e49e4dff241",
    "Noctium/Frontend/Core/Expression/Bytes.lean":
        "69fd0f6722a4eb634b87231bebda87b037f6aea947ad3d846afaa825b114d01f",
    "Noctium/Frontend/Core/Expression/BytesWire.lean":
        "f6d4bc38f9759043ac48e61223aaece9b97737a30b1b1358025b279b3ee96dcf",
    "Noctium/Frontend/Core/Expression/Control.lean":
        "3786bed7df76366c5c524ccfc4d04ebb6c941e583212e4da71d93470daf00949",
    "Noctium/Frontend/Core/Expression/ControlCommitment.lean":
        "5c31f0a13664b73b64be25da5c196bbe09b0918e73e893c23218633bee80911e",
    "Noctium/Frontend/Core/Expression/ControlScope.lean":
        "1c643f2d92b3e22168429b9f9adc6f552e9ac44bc26e25b4e653d4acbcfb23a9",
    "Noctium/Frontend/Core/Expression/Curves.lean":
        "9e307138c0c0ce39f405f39a3ead7d6c1d88398d2ace75fcd36c18cd2c450134",
    "Noctium/Frontend/Core/Expression/Hashes.lean":
        "076ec82b5720c84cf079059c200581cd71742f9ab569f5b45cb0ba3c535aa48f",
    "Noctium/Frontend/Core/Expression/Number.lean":
        "fb8aae6cfb704b0096787510deb7f63c46b268b5ef10bb2193098c1dd71bf246",
    "Noctium/Frontend/Core/Expression/NumberArithmetic.lean":
        "2b8d4fbae44f87d260a2997c8784fd0dc9fdaa88a6c6c3308d1b4852eae33b67",
    "Noctium/Frontend/Core/Expression/NumberCast.lean":
        "fc7f6d780264332a344696296a4ec5df1110c6bedfb542689dfc4a0bc86868ac",
    "Noctium/Frontend/Core/Expression/NumberChoice.lean":
        "372bdaf031e3aa7949435d2dce4f1ea80157d9b41390bee582e3cb612f122ce7",
    "Noctium/Frontend/Core/Expression/NumberJoin.lean":
        "e1a5d65e58f417c36ad284e3aa7bcbd5edf94b1181f42414dc37908c5cf8113a",
    "Noctium/Frontend/Core/Expression/Shared.lean":
        "cde71fb019104b3b69e9a629cc3094d01a0220c265bdad166e4e784b56100df3",
    "Noctium/Frontend/Core/LongList.lean":
        "46c62902175543d2f35407a0ebdbf7ab5839683732cdc35663ef489c19a97790",
    "Noctium/Frontend/Core/StatementAction.lean":
        "2ac9e2e5ab0fc6b26f037f7ce9d2d579f7769dd5da93b67b7791e2f9e052cc76",
    "Noctium/Frontend/Core/Totality.lean":
        "83b9203720fbd61ca42fd39297020d70e3b3a864ce0857a5a74b6331ee31f955",
    "Noctium/Frontend/Core/Circuits.lean":
        "ef41375c977e889b80da097e3f18d84e699bf025288a9663ddacf14876a9ffda",
    "Noctium/Frontend/Core/CoinState.lean":
        "b0fc0191d286b69338bfb0d7f41ff5c845f504561507c50941b7e5ec8e60684b",
    "Noctium/Frontend/Core/Coins.lean":
        "4fb22dd9daea58db9d888026432165486cf971f06bf790e8c8cc3430bd356421",
    "Noctium/Frontend/Core/Commands.lean":
        "427c991fea56be0d256dd61f9940f19691f3f996807c0e58a1fa7fe04b932599",
    "Noctium/Frontend/Core/Constructor.lean":
        "86b96d846836d6dffe9924f63a7f080ebad2e493ab55a64dd3e73b46a4f051cb",
    "Noctium/Frontend/Core/ConstructorInputs.lean":
        "913d887f248c041dccfb7e971223e0f59780c2e4e0f3e2eeb0055a9101059db6",
    "Noctium/Frontend/Core/Contract.lean":
        "d8229d4d50cbe96fd2ef85a3b464a5ef7eecd7bc7a6870ab8275ac2724c511f8",
    "Noctium/Frontend/Core/Effects.lean":
        "78bec3a402aa193833278a99e669d425120813cfc2547e23680bdc2714997ad8",
    "Noctium/Frontend/Core/Entry.lean":
        "602e97f6e50ded196cb265e62af0bbe2db990598ecc6af719fa749b9a827cb5c",
    "Noctium/Frontend/Core/EntryChecks.lean":
        "8f2c5bf665c08431d4d66e3198ac5c12cbb15b7fbaee024717a1caf1e5b43c84",
    "Noctium/Frontend/Core/Events.lean":
        "b1c7fd336c4ba4504f4b7b738940783d1b4886684f67fbe449260d0f7d8cd0eb",
    "Noctium/Frontend/Core/Expressions.lean":
        "1f8faebe3a0317f27731d0f11d2e9094fd743af89cb78bdb92a80d02a72fafb9",
    "Noctium/Frontend/Core/Fields.lean":
        "f7a672aabcc455549c60489c0e9e9ae72af9fa11650fc4cdf6899fccb09efe00",
    "Noctium/Frontend/Core/Grammar.lean":
        "c98fae4d10a2227cf9693caad47938e7cab0db32128f579529359e68a9612fd8",
    "Noctium/Frontend/Core/MerkleLeaves.lean":
        "5db5a5556ef5cde4acabf71f59333c76784300c24cc4c4d907629700c9471235",
    "Noctium/Frontend/Core/ModuleCommands.lean":
        "0d160d4bfc5f847015e2ad810d335cdb5338c01aa8cb71ebf248adccc395d4e2",
    "Noctium/Frontend/Core/NominalPositions.lean":
        "841ef0599fa9dfe669fd0f5e65caf23dd310c47aa60e2d0b9cc7c839b5cfdcbe",
    "Noctium/Frontend/Core/Operations.lean":
        "6e309b44fb64b256985584f8364510c0a69afc96670d81e33d13aed3f0a172a9",
    "Noctium/Frontend/Core/Paths.lean":
        "07670c62ca8d6392422931677a52279da2af2154c9fce9b69e1f9fadf51a882b",
    "Noctium/Frontend/Core/Records.lean":
        "e17534d6378cbe21ed2f462e7e63198b85a0f5e0134f635e348fcd3e37db200f",
    "Noctium/Frontend/Core/Registry.lean":
        "c0e77c21868093ac57b50fb57695e61ea50e964b4f411c7b0927ae6e22832147",
    "Noctium/Frontend/Core/Returns.lean":
        "e0015f27c50d08f1dff236a8052790f9fd8b4ba67e857b6a1c486118f63a354e",
    "Noctium/Frontend/Core/StateDeclarations.lean":
        "c2a3f3388fe68c3becdfd3922161de15e6b9322c1e04f9327a72a2ef120baa19",
    "Noctium/Frontend/Core/Statements.lean":
        "5dcfe7e1859155563065cf063fde1ab7012219df3a172087a0743469fb9b3dd8",
    "Noctium/Frontend/Core/Storage.lean":
        "88f753dd270e36c85602a107f9ed7f399aa9c6291044005b6f0a15297b1491b9",
    "Noctium/IR.lean":
        "604f48e9e5741741749db7dc28bcc4726cc14f1c32d9d791f1fdee42436625cc",
    "Noctium/IR/Circuit.lean":
        "7f5b57056adcfcb9e2cf7724dc3e48979169fbb8a4af221d66ad1733a24b8908",
    "Noctium/IR/CircuitValidation.lean":
        "83829bd25990aa96e3b5e36a088e2b551d1c801137f7282fc9fff4000762756f",
    "Noctium/IR/ConstructorValidation.lean":
        "ae6478ead545ee3c97aa349db1b951926c96ad55335049ea9c280990c5b0c9cb",
    "Noctium/IR/Contract.lean":
        "bdc0c7033749670c42b2abce8f8f1cc64c002925478434f4aa8426f7950dc846",
    "Noctium/IR/Effect.lean":
        "ceb08eb67726f83c97189c0fe9b10fdaa8cc2ae0dafa3a29b23f208656b892b2",
    "Noctium/IR/EffectValidation.lean":
        "227c008110f8ec2c81393317d8db31cd0fcf70efe3e2fd90d3ee1f9d3aa9a9be",
    "Noctium/IR/EntrypointValidation.lean":
        "90245b8ca3f8d329b9591fd667db07dba5a0220791a2399a60ef4667b4a7a842",
    "Noctium/IR/Expression.lean":
        "ddd47958f214a6a060a823c2dabe7b54823ad81dca0bf449104f9aa4b8fa024d",
    "Noctium/IR/ExpressionValidation.lean":
        "c10f1fc4c56add6d8e9c35297db899f1d5401bd7c6d2bdb30d392cbe801e6ca1",
    "Noctium/IR/HashLayout.lean":
        "f2c48c79171db5a48ca2f4715930ed328716ea7bbf9b95903295b5c04cdc02a5",
    "Noctium/IR/LedgerValidation.lean":
        "708ee7bc6c87d9c1dc915873bf5ae4c46604d5954b732a15d7b58a6fb883d537",
    "Noctium/IR/LedgerValue.lean":
        "f2b1252da4435decd87631786d88ab27080214cc17930bc8cb25c8fa4b24ea20",
    "Noctium/IR/ReturnValidation.lean":
        "52d8d630f8060d29eabf80531218f0a5f087cd49a947da561315bcc2d56535ca",
    "Noctium/IR/ValidationBasis.lean":
        "429f0aefb1245592d0ec3bb89c9f42141fb3c3b6226e8b4e83b7ca97092282b3",
    "Noctium/Semantics.lean":
        "de0adbd99b7014b556db90bacbee9ce97b4a25ea164c22c4c1aff40d177919a2",
    "Noctium/Semantics/EffectStep.lean":
        "bd97fcb81e4510ca6821fe56058a8fe27cc43d62e2af2280b7c8a2b41768b18c",
    "Noctium/Semantics/Expression.lean":
        "04e54fb64cf6478796be39e6e8fca30d5ae7ba6125d88e048f66fd1f6a09cfc3",
    "Noctium/Semantics/Storage.lean":
        "7004cbff99bb04a64c99046c81bd6de11ec12cab9f5ad0fd779915a5ee67cbe4",
    "Noctium/Semantics/Values.lean":
        "38804ec2aff9bfa46b49cfb5bb7adc96add662b8c186d8696b982a1854dfbad6",
    "proofs/SDKScalarSource.lean":
        "d35fb0ac50011c456db289dda357f07bc31e8fb56e94df029d5d156f424114b6",
    "proofs/SDKScalarPolicy.lean":
        "177269a425bd6e9c6c4ad4470a793f7d542a64f70fac19cc7ff210cde0a55866",
    "proofs/SDKScalarVerification.lean":
        "e76ae46b149606c6076e8c07c2bed1bbbf65768fa08f289c7b8c0f6aec7792c9",
    "proofs/SDKScalarElaboration.lean":
        "f4b1ddb0b204986da64272f0838c5ebfec43be948d1fc6a56075f2f90c3529d0",
}

FRAME_SHA256 = "dee7474ddda1ed747fcade43f0182bdbbaa3b28945984c487b6dd8560b1ce420"


def check_inputs(root):
    PARTS["check_parts"](root, SUPPORT)
    for path, digest in {SOURCE: SOURCE_SHA256, FRAME: FRAME_SHA256, RETAINED: REPORT, **SUPPORT}.items():
        VERIFIER["check"](root / path, digest)


def replay(directory, exporter):
    root = Path(__file__).resolve().parents[2]
    check_inputs(root)
    VERIFIER["audit_report"](
        directory, exporter, module="proofs.SDKScalarSourceReconstruction", stem=SCOPE,
        report_pin=REPORT, model_pin=VERIFIER["MODEL"], proofs_pin=PROOFS,
    )
    check_inputs(root)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: check-sdk-scalar-source-reconstruction.py DIRECTORY LEANEXPORT")
    replay(Path(sys.argv[1]), sys.argv[2])
