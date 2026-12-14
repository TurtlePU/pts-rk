(** Public packet for a prescribed six receiver. The same existential
    witness is both the written deduction and the paid signed child. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds ArithmeticFormulaActions.
From ManuscriptPassCertificateCost Require Growth Nested Double.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptSignedSubstitution Require Export Answer Window.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term.
Definition packet b c B V H n d x y:=BEx c(And(fact(sh H)(Succ(sh V))(opcode_of b)[sh n;Var 0;sh x;sh y])
 (Storage.paid(sh(Add B d))(Var 0))).
Lemma packet_ren b c B V H n d x y f:rename_formula f(packet b c B V H n d x y)=
 packet b(rn f c)(rn f B)(rn f V)(rn f H)(rn f n)(rn f d)(rn f x)(rn f y).
Proof. unfold packet,BEx;cbn[rename_formula];rewrite fact_rename,Growth.paid_ren;cbn[map rename_term lift_rename];
 rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma put G b c B V H n d x y r (fit:derives G(Le r c))(row:derives G(fact H(Succ V)(opcode_of b)[n;r;x;y]))
 (paid:derives G(Storage.paid(Add B d)r)):derives G(packet b c B V H n d x y).
Proof. apply(ex_intro _ _ r);unfold packet,inst;cbn[subst_formula];rewrite fact_subst,Growth.paid_sub;
 cbn[map subst_term replace_zero];rewrite !ArithmeticEquality.instantiate_shift_term;exact(and_intro _ _ _ fit(and_intro _ _ _ row paid)). Qed.
Theorem paid G e b n d x y(F:derives G(setup e))(A:derives G(answer e b n d x y)):
 derives G(packet b(price e)(e 14)(e 10)(e 11)n d x y).
Proof. eapply Answer.take;[exact A|];intros J f m r fit row trace;rewrite packet_ren.
 pose proof(m _ F)as M;rewrite setup_ren in M.
 eapply put;[unfold price,RoundLogic.mapped in fit;unfold price;rewrite ArithmeticTermTowerBounds.iterate_rename;exact fit|exact row|].
 exact(Growth.accepted J _ _ _ _ _ _ _ (get _ _ traces M)trace(reflexive _ _)(Storage.raw _ _ _ (get _ _ operand_room M))). Qed.
Theorem structural G e d r a h(F:derives G(setup e))(tr:derives G(trace e d r))
 (payload:derives G(Le(e 14)(Double.ceiling a)))(source:derives G(Le d(Double.ceiling h))):
 derives G(Le r(Double.ceiling(Double.score a h))).
Proof. exact(Nested.accepted G _ _ _ _ _ _ _ _ (get _ _ traces F)tr payload
 (transitive _ _ _ _ (get _ _ operand_room F)payload)source). Qed.
Print Assumptions paid.
Print Assumptions structural.
