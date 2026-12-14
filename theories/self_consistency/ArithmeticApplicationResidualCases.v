(** Inspect genuine body, function and argument substitutions after a source
    beta. An exposed head comes with its actual contractum and all three
    shorter suffixes to the original endpoints. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticLambdaWorkerProfile
 ArithmeticNormalHistorySyntax ArithmeticFactTransport ArithmeticApplicationHistoryCases ArithmeticRawApplicationAgreement ArithmeticNeutralApplicationResiduals ArithmeticResidualTriple
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticTypedSourceParallelContractum.
Module ArithmeticApplicationResidualCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term.
Local Abbreviation app:=(binary TApp).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation beta:=ArithmeticParallelPassViewSyntax.beta.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation row:=ArithmeticNeutralApplicationResiduals.row.
Local Abbreviation next0:=ArithmeticTypedSourceParallelContractum.next.
Definition capture p q s n r u F A k z f a:=And (Le (Succ k) r) (And (beta p f a z)
 (And (pre (p 0)(p 5) n z u k)(And (pre (q 0)(q 5) n f F k)(pre (s 0)(s 5) n a A k)))).
Definition exposed G p q s n r u F A B:=forall J g k z f a,ext G J g->
 derives J (capture (ren g p)(ren g q)(ren g s)(rn g n)(rn g r)(rn g u)(rn g F)(rn g A) k z f a)->derives J (rename_formula g B).
Definition raw G p q s n t f a x r u F A y v w H I L
 (P:derives G (frame p)) (Q:derives G (frame q)) (S0:derives G (frame s)) (E:derives G (Eq t (app f a)))
 (W:derives G (row p n t x r u y H)) (U:derives G (row q n f x r F v I)) (V:derives G (row s n a x r A w L)):derives G (Eq y (app v w)).
Proof.
 eapply (ArithmeticRawApplicationAgreement.application G p q s x f a);[exact P|exact Q|exact S0| |eapply and_left;exact U|eapply and_left;exact V].
 eapply ArithmeticFactTransport.transport;[|eapply and_left;exact W];repeat first [split|exact tt|apply eq_reflexivity|exact E].
Qed.
Definition rows G p q s n t f a x r u F A y v w H I L B
 (P:derives G (frame p)) (Q:derives G (frame q)) (S0:derives G (frame s)) (E:derives G (Eq t (app f a)))
 (W:derives G (row p n t x r u y H)) (U:derives G (row q n f x r F v I)) (V:derives G (row s n a x r A w L))
 (plain:derives G (Imp (Eq u (app F A)) B)) (hit:exposed G p q s n r u F A B):derives G B.
Proof.
 pose proof (and_right _ _ _ W) as wh;pose proof (and_right _ _ _ U) as uh;pose proof (and_right _ _ _ V) as vh.
 eapply (ArithmeticApplicationHistoryCases.analyze G p q s n y v w u F A r H I L);
 [exact P|exact Q|exact S0|exact wh|exact uh|exact vh|eapply raw;[exact P|exact Q|exact S0|exact E|exact W|exact U|exact V]|exact plain|].
 intros J g k z v0 w0 m K D1 D2 D3 contracted;eapply (hit _ g k z v0 w0 m).
 apply and_intro;[exact K|apply and_intro;[exact contracted|apply and_intro;[|apply and_intro]]].
 - eapply (ArithmeticApplicationHistoryCases.suffix _ (ren g p));[pose proof (m _ wh) as h;rewrite ArithmeticNormalHistorySyntax.history_rename in h;exact h|exact K|exact D1].
 - eapply (ArithmeticApplicationHistoryCases.suffix _ (ren g q));[pose proof (m _ uh) as h;rewrite ArithmeticNormalHistorySyntax.history_rename in h;exact h|exact K|exact D2].
 - eapply (ArithmeticApplicationHistoryCases.suffix _ (ren g s));[pose proof (m _ vh) as h;rewrite ArithmeticNormalHistorySyntax.history_rename in h;exact h|exact K|exact D3].
Qed.
Definition lift G p q s n r u F A B J g (m:ext G J g) (hit:exposed G p q s n r u F A B):
 exposed J (ren g p)(ren g q)(ren g s)(rn g n)(rn g r)(rn g u)(rn g F)(rn g A)(rename_formula g B).
Proof.
 intros K h k z a b mh H;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (hit K (fun i=>h(g i)) k z a b (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mh));eapply (eq_rect _ (derives K) H).
 unfold capture,beta,ArithmeticParallelPassViewSyntax.radius,ArithmeticParallelPassViewSyntax.beta_body,ArithmeticParallelPassViewSyntax.contracted,ren;
 repeat rewrite ArithmeticEquality.rename_term_comp;reflexivity.
Qed.
Theorem analyze G p q s n t f a x r u F A j h l B
 (P:derives G (frame p)) (Q:derives G (frame q)) (S0:derives G (frame s)) (E:derives G (Eq t (app f a)))
 (W:derives G (next0 p n t x j r u)) (U:derives G (next0 q n f x h r F)) (V:derives G (next0 s n a x l r A))
 (plain:derives G (Imp (Eq u (app F A)) B)) (hit:exposed G p q s n r u F A B):derives G B.
Proof.
 eapply (ArithmeticResidualTriple.three G (ArithmeticResidualTriple.Input p n t x r u j) (ArithmeticResidualTriple.Input q n f x r F h)
 (ArithmeticResidualTriple.Input s n a x r A l));[exact W|exact U|exact V|].
 intros J g y H v I w L m wh uh vh.
 eapply (rows J (ren g p)(ren g q)(ren g s)(rn g n)(rn g t)(rn g f)(rn g a)(rn g x)(rn g r)(rn g u)(rn g F)(rn g A) y v w H I L).
 - pose proof (m _ P) as pp;rewrite frame_rename in pp;exact pp.
 - pose proof (m _ Q) as qq;rewrite frame_rename in qq;exact qq.
 - pose proof (m _ S0) as ss;rewrite frame_rename in ss;exact ss.
 - pose proof (m _ E) as ee;cbn [rename_formula] in ee;rewrite binary_rename in ee;exact ee.
 - exact wh.
 - exact uh.
 - exact vh.
 - pose proof (m _ plain) as pp;cbn [rename_formula] in pp;rewrite binary_rename in pp;exact pp.
 - exact (lift _ _ _ _ _ _ _ _ _ _ _ _ m hit).
Qed.
End ArithmeticApplicationResidualCases.
Print Assumptions ArithmeticApplicationResidualCases.analyze.
