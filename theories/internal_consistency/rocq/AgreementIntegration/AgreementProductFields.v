(** The object-EA product projection, including the codomain at successor
    depth. Both source erasures and the signed certificate can be arbitrary. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticBinaryConstructors.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptSignedShift Require Induction.
From AgreementIntegration Require Import AgreementProductView AgreementProjectedRows AgreementProjectedRanks AgreementWitnessJoin
 AgreementProductPacket AgreementSymbolicProjection AgreementOpeningFrame AgreementProjectedShift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Definition bare_codomain G p q n a b c d A B C D L U v w (h:supply G p)(o:opening G p q)
 (left:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n a b A B L v)(right:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n c d C D U w)
 (path:derives G(witness(p 11)(p 12)n(lam dummy(v 10))(lam dummy(w 10)))):
 derives G(witness(q 13)(q 14)(Succ n)(v 10)(w 10)).
Proof.
 apply(body_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h o left right).
 eapply(read _ _ _ _ _ _ _ path);intros J f e mv tree;rewrite witness_ren.
 pose(h':=move _ _ _ _ mv h);pose(o':=move_opening _ _ _ _ _ mv o).
 pose(l:=move_view _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv left);pose(r:=move_view _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv right).
 pose(F:=shift_setup _ _ _ o').
 eapply(match_bodies _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h' o' l r).
 apply(Induction.walk _ _ true _ e _ _ Zero F);[|apply ArithmeticOrderDeductions.zero].
 unfold lam in tree;rewrite !ArithmeticBinaryConstructors.binary_rename in tree;exact tree.
Qed.
Definition conclusion p q n a b c d A B C D:=
 And(Eq a c)(And(Eq b d)(fields(p 0)(p 1)(p 11)(p 12)(q 13)(q 14)n A B C D)).
Theorem product_fields G p q n a b c d A B C D L U e (h:supply G p)(o:opening G p q)
 (P:derives G(erases(p 0)(p 1)n(prod a b A B)L))(Q:derives G(erases(p 0)(p 1)n(prod c d C D)U))
 (E:derives G(signed(p 0)(p 1)n e L U)):derives G(conclusion p q n a b c d A B C D).
Proof.
 eapply(products _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h P Q E).
 intros J f mv K g mg v w t l r di dj ea eb da ab.
 unfold conclusion;cbn [rename_formula];apply and_intro;[exact ea|apply and_intro;[exact eb|]];rewrite !fields_ren.
 pose(h':=move _ _ _ _ mg(move _ _ _ _ mv h));pose(o':=move_opening _ _ _ _ _ mg(move_opening _ _ _ _ _ mv o)).
 exact(pack _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
 (domain_row _ _ _ _ _ _ _ _ _ _ _ _ l)(domain_row _ _ _ _ _ _ _ _ _ _ _ _ r)
 (codomain_row _ _ _ _ _ _ _ _ _ _ _ _ l)(codomain_row _ _ _ _ _ _ _ _ _ _ _ _ r)da
 (bare_codomain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h' o' l r ab)).
Qed.
Print Assumptions bare_codomain.
Print Assumptions product_fields.

From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticFormulaActions ArithmeticDiscreteOrder.
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation sh:=shift_term.
Definition common_grade W T a c:=BEx W (And(fact(sh T)(Succ(sh W))Natural[sh a;Var 0])
 (fact(sh T)(Succ(sh W))Natural[sh c;Var 0])).
Lemma common_ren W T a c f:rename_formula f(common_grade W T a c)=common_grade(rn f W)(rn f T)(rn f a)(rn f c).
Proof. unfold common_grade,BEx;cbn [rename_formula];rewrite !fact_rename;cbn [map rn];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma common G W T a c i j (left:derives G(fact T(Succ W)Natural[a;i]))(right:derives G(fact T(Succ W)Natural[c;j]))
 (eq:derives G(Eq i j)):derives G(common_grade W T a c).
Proof. apply(ex_intro _ _ i);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite !fact_subst;cbn [map subst_term replace_zero].
 rewrite !ArithmeticEquality.instantiate_shift_term;apply and_intro;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ 1 left)|].
 apply and_intro;[exact left|eapply two_equal;[apply eq_reflexivity|exact(ArithmeticEquality.symmetry _ _ _ eq)|exact right]].
Qed.
Theorem decoded_fields G p q n a b c d A B C D L U e (h:supply G p)(o:opening G p q)
 (P:derives G(erases(p 0)(p 1)n(prod a b A B)L))(Q:derives G(erases(p 0)(p 1)n(prod c d C D)U))
 (E:derives G(signed(p 0)(p 1)n e L U)):
 derives G(And(And(common_grade(p 2)(p 3)a c)(common_grade(p 2)(p 3)b d))(conclusion p q n a b c d A B C D)).
Proof.
 apply and_intro;[|exact(product_fields _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h o P Q E)].
 eapply(products _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h P Q E).
 intros J f mv K g mg v w t l r di dj ea eb da ab;cbn [rename_formula];rewrite !common_ren;apply and_intro.
 - eapply common;[exact(domain_rank _ _ _ _ _ _ _ _ _ _ _ _ l)|exact(domain_rank _ _ _ _ _ _ _ _ _ _ _ _ r)|exact di].
 - eapply common;[exact(codomain_rank _ _ _ _ _ _ _ _ _ _ _ _ l)|exact(codomain_rank _ _ _ _ _ _ _ _ _ _ _ _ r)|exact dj].
Qed.
Print Assumptions decoded_fields.
