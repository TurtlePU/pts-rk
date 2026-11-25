(** Construct the singleton's observer, maps and worker before running the
    two weighted deductions. The consumer receives the actual selected tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticDomainSyntax ArithmeticTypedSingleSetup ArithmeticHereditaryNormalSetup
 ArithmeticTypingOffsetSetup ArithmeticFusedOuterRootNames ArithmeticFusedOuterRootOutput ArithmeticFusedOuterApplicationFamily
 ArithmeticFusedOuterRootPriceChoice ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureSourceObserver ArithmeticFusedOuterChoice
 ArithmeticFusedFutureLiftedBudget ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider.
Module ArithmeticFusedOuterRootSelect.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation root:=ArithmeticFusedOuterRootNames.physical_root.
Local Abbreviation horizon:=ArithmeticFusedOuterRootNames.horizon.
Local Abbreviation single:=ArithmeticTypedSingleSetup.rename_parameters.
Local Abbreviation input:=ArithmeticFusedOuterRootOutput.input.
Local Abbreviation selected:=ArithmeticFusedOuterRootOutput.selected.
Local Abbreviation output:=ArithmeticFusedOuterRootOutput.output.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Definition priced s:=ArithmeticFusedOuterRootPriceChoice.priced (ArithmeticFusedFutureFrameEntries.width s)
 (ArithmeticFusedFutureFrameEntries.duration s) (ArithmeticFusedFutureFrameEntries.worker s).
Definition accepts G H n D A u I e t B c X:=forall J f,mv G J f->forall W maps tables R N q U Z,
 let E:=ext (rn f I) (rn f u) in
 let s:=root (single f H) (rn f n) (rn f D) (rn f A) E (rn f e) W maps tables R N q U Z in
 priced s->derives J (selected s)->derives J (output s (rn f n) (rn f D) E (rn f t) (rn f B) (rn f c))->derives J (rename_formula f X).
Definition table_case G H n D A u I e X:=forall J f,mv G J f->forall W maps tables R N q U Z,
 let E:=ext (rn f I) (rn f u) in
 let s:=root (single f H) (rn f n) (rn f D) (rn f A) E (rn f e) W maps tables R N q U Z in
 priced s->derives J (selected s)->derives J (rename_formula f X).
Definition choose_observer_tables G H n D A u I e R N q U Z X
 (prefix:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticFusedOuterRootNames.prefix H e R N q)))
 (observer:derives G (conditions (ArithmeticFusedOuterRootNames.observer H e R N q U Z)))
 (use:table_case G H n D A u I e X):derives G X.
Proof.
 eapply (ArithmeticFusedOuterRootPriceChoice.choice G (ArithmeticTypedSingleSetup.new_source H) (ext D A) D
  (ArithmeticFusedOuterRootNames.basis H n (ext I u) e R N q U Z) (horizon H e)).
 intros J f move maps W tables price fund chosen.
 rewrite ArithmeticFusedOuterRootNames.basis_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedOuterRootNames.horizon_ren in price,fund.
 rewrite ArithmeticFusedOuterRootNames.basis_ren,!ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedOuterRootNames.horizon_ren in chosen.
 pose proof (move _ prefix) as p0;rewrite ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticFusedOuterRootNames.prefix_ren in p0.
 pose proof (move _ observer) as m0;rewrite conditions_rename,ArithmeticFusedOuterRootNames.observer_ren in m0.
 pose (s:=root (single f H) (rn f n) (rn f D) (rn f A) (ext (rn f I) (rn f u)) (rn f e)
  W maps tables (rn f R) (rn f N) (fun i=>rn f (q i)) (rn f U) (rn f Z)).
 assert (paid:derives J (selected s)) by (apply and_intro;[exact p0|apply and_intro;[exact m0|apply and_intro;assumption]]).
 exact (use J f move W maps tables _ _ _ _ _ price paid).
Defined.
Lemma single_comp H f g:single g (single f H)=single (fun i=>g (f i)) H.
Proof. unfold single,ArithmeticTypedSingleSetup.rename_parameters;rewrite ArithmeticTypedSingleSetup.map_parameters_compose;
 apply ArithmeticTypedSingleSetup.map_parameters_ext;intro t;apply ArithmeticEquality.rename_term_comp. Qed.
Definition choose_tables G H n D A u I e X (use:table_case G H n D A u I e X):derives G X.
Proof.
 eapply (ArithmeticFusedFutureSourceObserver.construct G (ArithmeticFusedFutureBinderChoice.source (ArithmeticTypedSingleSetup.new_source H)) (horizon H e)).
 intros J f move R N q U Z prefix observer.
 rewrite ArithmeticFusedFutureBinderChoice.source_ren,ArithmeticFusedOuterRootNames.horizon_ren in prefix,observer.
 eapply (choose_observer_tables J (single f H) (rn f n) (rn f D) (rn f A) (rn f u) (rn f I) (rn f e) R N q U Z);
 [exact prefix|exact observer|].
 intros L g next W maps tables R1 N1 q1 U1 Z1 E s price paid.
 unfold s,E in price,paid;rewrite single_comp,!ArithmeticEquality.rename_term_comp in price,paid.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use L (fun i=>g (f i)) (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ move next) W maps tables R1 N1 q1 U1 Z1);[exact price|exact paid].
Defined.
Definition evaluate (method:ArithmeticFusedOuterApplicationFamily.physical) G H n D A u a av I e t B c X
 (inp:derives G (input H n D A u a av I t B c)) (use:accepts G H n D A u I e t B c X):
 table_case G H n D A u I e X.
Proof.
 intros J f move W maps tables R N q U Z E s price paid.
 pose proof (move _ inp) as i0;rewrite ArithmeticFusedOuterRootOutput.input_ren in i0.
 apply (use J f move W maps tables R N q U Z price paid).
 exact (ArithmeticFusedOuterRootOutput.compute method _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i0 paid).
Defined.
Definition with_observer (method:ArithmeticFusedOuterApplicationFamily.physical) G H n D A u a av I e R N q U Z t B c X
 (inp:derives G (input H n D A u a av I t B c))
 (prefix:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticFusedOuterRootNames.prefix H e R N q)))
 (observer:derives G (conditions (ArithmeticFusedOuterRootNames.observer H e R N q U Z)))
 (use:accepts G H n D A u I e t B c X):derives G X.
Proof. eapply choose_observer_tables;[exact prefix|exact observer|eapply evaluate;[exact method|exact inp|exact use]]. Defined.
Definition run (method:ArithmeticFusedOuterApplicationFamily.physical) G H n D A u a av I e t B c X
 (inp:derives G (input H n D A u a av I t B c)) (use:accepts G H n D A u I e t B c X):derives G X.
Proof. eapply choose_tables; eapply evaluate;[exact method|exact inp|exact use]. Defined.
End ArithmeticFusedOuterRootSelect.
Print Assumptions ArithmeticFusedOuterRootSelect.run.
