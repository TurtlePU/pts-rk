(** Project the actual lambda and product histories together and compare
    their domain substitutions and normalized domain endpoints. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticParallelPassObservation ArithmeticNormalHistorySyntax ArithmeticProductResidualHistories
 ArithmeticBinderResidualAgreement ArithmeticGreedyProductProjection ArithmeticParallelPassNodeView ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticTypedSourceParallelContractum ArithmeticDomainSyntax ArithmeticLambdaWorkerProfile.
Module ArithmeticPairedBinderHistories.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation branch:=ArithmeticProductResidualHistories.Binder.branches.
Local Abbreviation next0:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation Lam:=(binary TLam).
Definition witness W R p q n x A t C u z r (a b:nat->term):=
 And (branch true W R p n Zero x A t u r (a 0)(a 1)(a 2)(a 3)(a 4)(a 5)(a 6))
 (And (branch false W R q n Zero x A C z r (b 0)(b 1)(b 2)(b 3)(b 4)(b 5)(b 6))
 (And (Eq (a 0)(b 0)) (And (Eq (a 1)(b 1)) (Eq (a 3)(b 3))))).
Lemma witness_ren W R p q n x A t C u z r a b f:rename_formula f (witness W R p q n x A t C u z r a b)=witness
 (rn f W)(rn f R)(ren f p)(ren f q)(rn f n)(rn f x)(rn f A)(rn f t)(rn f C)(rn f u)(rn f z)(rn f r)(ren f a)(ren f b).
Proof. unfold witness;cbn [rename_formula];rewrite !ArithmeticProductResidualHistories.Binder.branches_ren;reflexivity. Qed.
Definition slots l d e a b h j (i:nat):=nth i [l;d;e;a;b;h;j] Zero.
Definition right G p q n x A t C T u z r l a X (P:derives G (frm p)) (Q:derives G (frm q)) (T0:derives G (Eq T (Pi A C)))
 (H:derives G (branch true (p 2)(p 1) q n Zero x A t u r (a 0)(a 1)(a 2)(a 3)(a 4)(a 5)(a 6))) (K:derives G (next0 p n T x l r z))
 (use:forall J f s b,ext G J f->derives J (frm s)->derives J (witness (rn f (p 2))(rn f (p 1))(ren f q) s (rn f n)(rn f x)(rn f A)(rn f t)(rn f C)(rn f u)(rn f z)(rn f r)(ren f a) b)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticProductResidualHistories.Binder.next false G p n T A C x z r l);[exact P|exact T0|exact K|].
 intros J f s lift d e v w h i m S B.
 pose proof (m _ H) as ll;rewrite ArithmeticProductResidualHistories.Binder.branches_ren in ll.
 pose proof (m _ P) as mm;rewrite ArithmeticParallelPassObservation.frame_rename in mm.
 pose proof (m _ Q) as qq;rewrite ArithmeticParallelPassObservation.frame_rename in qq.
 eapply (use J f s (slots lift d e v w h i) m S);apply and_intro;[exact ll|apply and_intro;[exact B|]].
 eapply ArithmeticBinderResidualAgreement.align;[exact (and_left _ _ _ mm)|exact qq|exact S|exact ll|exact B].
Qed.
Theorem project G p n x t T A body C u z r j l X (P:derives G (frm p)) (E:derives G (Eq t (Lam A body))) (F:derives G (Eq T (Pi A C)))
 (H:derives G (next0 p n t x j r u)) (K:derives G (next0 p n T x l r z))
 (use:forall J f q s a b,ext G J f->derives J (frm q)->derives J (frm s)->
 derives J (witness (rn f (p 2))(rn f (p 1)) q s (rn f n)(rn f x)(rn f A)(rn f body)(rn f C)(rn f u)(rn f z)(rn f r) a b)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticProductResidualHistories.Binder.next true G p n t A body x u r j);[exact P|exact E|exact H|].
 intros J f q lift d e v w h i m Q B.
 pose proof (m _ P) as pp;rewrite ArithmeticParallelPassObservation.frame_rename in pp.
 pose proof (m _ F) as eq;cbn [rename_formula] in eq;rewrite binary_rename in eq.
 pose proof (m _ K) as kk;rewrite ArithmeticTypedSourceParallelContractum.next_rename in kk.
 eapply (right J (ren f p) q (rn f n)(rn f x)(rn f A)(rn f body)(rn f C)(rn f T)(rn f u)(rn f z)(rn f r)(rn f l)(slots lift d e v w h i));[exact pp|exact Q|exact eq|exact B|exact kk|].
 intros K0 g s b mv S obs;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (mv _ Q) as qq;rewrite ArithmeticParallelPassObservation.frame_rename in qq.
 eapply (use K0 (fun i=>g(f i)) (ren g q) s (ren g (slots lift d e v w h i)) b (join _ _ _ _ _ m mv) qq S).
 change (ren f p 2) with (rn f (p 2)) in obs;change (ren f p 1) with (rn f (p 1)) in obs;repeat rewrite ArithmeticEquality.rename_term_comp in obs;exact obs.
Qed.
End ArithmeticPairedBinderHistories.
Print Assumptions ArithmeticPairedBinderHistories.project.
