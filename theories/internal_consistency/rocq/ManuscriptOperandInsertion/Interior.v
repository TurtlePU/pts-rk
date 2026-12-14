(** At an arbitrary retained depth, discharge both telescope premises of
    the actual six-rule CVar constructor. The old type is read from its
    original lookup. The new type is the output of its original Shift. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticContextInsertionSyntax ArithmeticIndexBump.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram HeadFacts.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptOperandWeakening Require Result VariableNode Install.
From ManuscriptOperandInsertion Require RecoveredRead Grades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Theorem write G a LV LH V I z B n D E D' E' k c i d j u v T T' g
 (funds:derives G(funded a))(room:derives G(Le(Workspace.price(a 6))(a 8)))
 (lm:derives G(CertificateLabels.model LV LH))(lr:derives G(Le(Workspace.price(a 6))LV))
 (bank:derives G(ArithmeticContextInsertionSyntax.model V(a 9)(Succ(a 8))B(Succ z)I(Succ V)))
 (path:derives G(ArithmeticContextInsertionSyntax.insertion I(Succ V)n D k D'))
 (oldctx:derives G(raw(a 4)(a 5)Context[n;D]))(newctx:derives G(raw(a 6)(a 7)Context[Succ n;D']))
 (map:derives G(Grades.mapped(a 0)(a 1)(a 10)(a 11)E E' k))
 (old:derives G(raw(a 2)(a 3)Lookup[D;i;T]))(gr:derives G(lookup(a 0)(a 1)E i g))
 (shift:derives G(graph(a 6)(a 7)k T T'))(idx:derives G(ArithmeticIndexBump.bump k i j))
 (num:derives G(raw(a 6)(a 7)Natural[c;i]))(new:derives G(raw(a 6)(a 7)Natural[d;j]))
 (source:derives G(Le(TypingProgram.node CVar[c])(a 0)))(sizes:Install.fit G(a 6)[Succ n;D';E';T';g])
 (wf:derives G(VariablePremises.wf(a 10)(a 11)(Succ n)D' E'))
 (es:derives G(Eq u(TypingProgram.var d)))(eh:derives G(Eq v(TypingProgram.var d))):
 derives G(Result.proof_at LV LH(a 10)(a 11)(Succ n)D' E'(TypingProgram.node CVar[c])u v T' g).
Proof.
 exact(VariableNode.written G a LV LH n D' E' g k c i d j T' u v funds lm lr source sizes num new idx es eh wf
 (Grades.use _ _ _ _ _ _ _ _ _ _ _ map idx gr)
 (RecoveredRead.lookup G a V I z B n D D' k i j T T' funds room bank path oldctx newctx old shift idx)).
Qed.
Print Assumptions write.
