(** A retained, originally typed spine produces the full dependent beta packet
    in the final observer. The two sequential substitutions, the common
    environment and the intermediate original binder are all constructed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticUniformRawReplacement
 ArithmeticFusedMixedSubstitutions ArithmeticFusedMixedWorker ArithmeticFusedMixedAdvance ArithmeticFusedMixedExport ArithmeticFusedSpineAdvance ArithmeticFusedSpineAllowance
 ArithmeticFusedSpineContinue ArithmeticFusedSpineOrigin ArithmeticFusedSpineReplay ArithmeticFusedSpineTrace ArithmeticFusedSpineStep ArithmeticFusedSpineTyping ArithmeticFusedZeroObserved
 ArithmeticWorkerBodyAtomicResult ArithmeticWorkerBodyRankOneResult ArithmeticFusedWorkerStep ArithmeticFusedWorkerRow ArithmeticWorkerConstructionSetup
 ArithmeticIdentityReplaceSetup ArithmeticBinaryConstructors.
Module ArithmeticFusedMixedCompletion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation resource:=ArithmeticFusedSpineAdvance.resource.
Local Abbreviation earlier:=ArithmeticFusedSpineAdvance.earlier.
Local Abbreviation bare:=ArithmeticFusedMixedSubstitutions.bare.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation size:=ArithmeticUniformRawReplacement.size.
Local Abbreviation move:=ArithmeticFusedSpineStep.move.
Local Abbreviation found:=ArithmeticFusedSpineAdvance.found.
Local Abbreviation inc:=ArithmeticFusedMixedExport.inclusion.
Local Abbreviation view:=ArithmeticFusedSpineTyping.observer.
Local Abbreviation wf:=ArithmeticFusedWorkerRow.wf.
Local Abbreviation room:=ArithmeticFusedZeroObserved.room.
Local Abbreviation guard:=ArithmeticFusedWorkerStep.guards.
Local Abbreviation shape:=(binary TLam).
Local Abbreviation product:=(binary TPi).
Local Abbreviation scope:=ArithmeticFusedSpineContinue.scope.
Local Abbreviation calls:=ArithmeticFusedMixedSubstitutions.calls.
Local Abbreviation allowance:=ArithmeticFusedMixedAdvance.allowance.
Local Abbreviation reserve:=ArithmeticWorkerBodyAtomicResult.reserve.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition start I P O Q N T J w m (f:nat->term):=let K:=src P in
 And (resource I P O N N T w m f) (And (earlier O P T w f) (And (bare O P Q m f)
 (And (allowance K Q N m) (And (reserve N m) (And (inc K Q) (And (view K J) (And (view N J)
 (And (wf Q (f 2) (f 3)) (guard J (size m) Zero (f 2) (f 9) (f 10) (f 12) (f 6)))))))))).
Lemma start_ren I P O Q N T J w m f g:rename_formula g (start I P O Q N T J w m f)=
 start (ArithmeticIdentityReplaceSetup.rename_parameters g I) (ArithmeticWorkerConstructionSetup.rename_parameters g P) (rename_parameters g O)
 (rename_parameters g Q) (rename_parameters g N) (rename_parameters g T) (rename_parameters g J) (rename_term g w) (rename_term g m) (move g f).
Proof. unfold start,wf;cbn [rename_formula];rewrite ArithmeticFusedSpineContinue.resource_ren,ArithmeticFusedSpineContinue.earlier_ren,
 ArithmeticFusedMixedSubstitutions.bare_ren,ArithmeticFusedMixedSubstitutions.allowance_ren,ArithmeticWorkerBodyAtomicResult.reserve_rename,
 ArithmeticFusedMixedExport.inclusion_ren,!ArithmeticFusedSpineTyping.observer_ren,ArithmeticCheckerFacts.fact_rename,
 ArithmeticFusedWorkerStep.guards_rename,ArithmeticUniformRawReplacement.size_rename;reflexivity. Qed.
Definition cut O Q J w m (f:nat->term) a:=And (Le (shape (f 9) (f 10)) (size w)) (And (Le (product (f 11) (f 12)) (size w))
 (room O Q J (Succ (f 0)) (ext (f 1) a) (f 2) (f 3) m m)).
Lemma cut_ren O Q J w m f a g:rename_formula g (cut O Q J w m f a)=cut (rename_parameters g O) (rename_parameters g Q) (rename_parameters g J)
 (rename_term g w) (rename_term g m) (move g f) (rename_term g a).
Proof. unfold cut;cbn [rename_formula];rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticUniformRawReplacement.size_rename,ArithmeticFusedZeroObserved.room_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition finish J m (f:nat->term):=ArithmeticFusedWorkerStep.completed J (size m) Zero (f 2) (f 3) (f 9) (f 10) (f 12) (f 6).
Lemma finish_ren J m f g:rename_formula g (finish J m f)=finish (rename_parameters g J) (rename_term g m) (move g f).
Proof. unfold finish;rewrite ArithmeticFusedWorkerStep.completed_rename,ArithmeticUniformRawReplacement.size_rename;reflexivity. Qed.
Definition values (f:nat->term) y Y i:=match i with 13=>y|14=>Y|_=>f i end.
Definition observed G I P O Q N T J w m f a b c y Y (H:derives G (start I P O Q N T J w m f))
 (F:derives G (found O P f a b c)) (C:derives G (cut O Q J w m f a)) (B:derives G (calls N (f 2) (f 10) (f 12) (f 6) y Y)):
 derives G (finish J m f).
Proof.
 pose (g:=values f y Y). assert (R:derives G (resource I P O N N T w m g)) by (get H).
 assert (A:derives G (bare O P Q m g)) by (get H).
 assert (OP:derives G (ArithmeticFusedMixedAdvance.operation O P N Q m g)).
 { unfold ArithmeticFusedMixedAdvance.operation;repeat (apply and_intro;[get A|]);exact B. }
 pose proof (ArithmeticFusedMixedAdvance.advance _ I P O Q N T w m g a b c R ltac:(get H) OP F ltac:(get H) ltac:(get C) ltac:(get C)) as E.
 assert (RP:derives G (ArithmeticFusedSpineTrace.resources I P N O m)) by (get R).
 eapply (ArithmeticFusedMixedWorker.finish _ P O (src P) Q J N m g a b c);[get RP|get H|get H|get H|exact F|exact E|get R|get H|get C|get H|get B|get B].
Defined.
Definition entered G I P O Q N T J w m f a b c (H:derives G (start I P O Q N T J w m f))
 (F:derives G (found O P f a b c)) (C:derives G (cut O Q J w m f a)):derives G (finish J m f).
Proof.
 pose (W:=ArithmeticWorkerBodyRankOneResult.code m).
 pose proof (push 2 W G _ H) as PH;unfold raise in PH;rewrite start_ren in PH.
 pose proof (push 2 W G _ C) as PC;unfold raise in PC;rewrite cut_ren in PC.
 pose proof (push 2 W G _ F) as PF;unfold raise,found in PF;rewrite ArithmeticFusedSpineOrigin.fields_ren in PF.
 pose proof (ArithmeticFusedMixedSubstitutions.produce G I P O Q N T w m f a b c ltac:(get H) ltac:(get H) ltac:(get H) F ltac:(get H) ltac:(get H) ltac:(get C) ltac:(get C)) as calls.
 eapply (eliminate 2 W);[|exact calls];unfold raise;rewrite finish_ren.
 eapply (observed _ (ArithmeticIdentityReplaceSetup.up_parameters 2 I) (ArithmeticWorkerConstructionSetup.up_parameters 2 P) (up_parameters 2 O) (up_parameters 2 Q)
 (up_parameters 2 N) (up_parameters 2 T) (up_parameters 2 J) (up 2 w) (up 2 m) (move (fun i=>2+i) f) (up 2 a) (up 2 b) (up 2 c) (Var 1) (Var 0));
 [apply under;exact PH|apply under;exact PF|apply under;exact PC|apply here].
Defined.
Definition complete G I P O Q N T J w m f (H:derives G (start I P O Q N T J w m f))
 (B:derives G (ArithmeticFusedSpineAllowance.fits O Q J m f)):derives G (finish J m f).
Proof.
 assert (R:derives G (resource I P O N N T w m f)) by (get H).
 assert (A:derives G (bare O P Q m f)) by (get H).
 pose proof (ArithmeticFusedSpineReplay.discover G O (src P) T w (f 2) (f 0) (f 1) (f 4) (f 5) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12)
 ltac:(get R) ltac:(get H) ltac:(get A)) as D.
 pose proof (push 3 (scope f) G _ H) as PH;unfold raise in PH;rewrite start_ren in PH.
 pose proof (push 3 (scope f) G _ (and_right _ _ _ D)) as V;unfold raise in V;cbn [rename_formula] in V;rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticUniformRawReplacement.size_rename in V.
 pose proof (push 3 (scope f) G _ B) as PB;unfold raise,ArithmeticFusedSpineAllowance.fits in PB;cbn [rename_formula] in PB.
 pose proof (ArithmeticFusedSpineAllowance.compare G O Q m f) as PZ.
 eapply (eliminate 3 (scope f));[|exact (and_left _ _ _ D)];unfold raise;rewrite finish_ren.
 eapply (entered _ (ArithmeticIdentityReplaceSetup.up_parameters 3 I) (ArithmeticWorkerConstructionSetup.up_parameters 3 P) (up_parameters 3 O) (up_parameters 3 Q)
 (up_parameters 3 N) (up_parameters 3 T) (up_parameters 3 J) (up 3 w) (up 3 m) (move (fun i=>3+i) f) (Var 2) (Var 1) (Var 0));[apply under;exact PH|apply here|].
 apply and_intro;[apply under;get V|apply and_intro;[apply under;get V|]]. unfold room;apply under.
 apply and_intro;[eapply transitive;[exact PZ|get PB]|apply and_intro;[eapply transitive;[exact PZ|get PB]|eapply transitive;[exact PZ|get PB]]].
Defined.
End ArithmeticFusedMixedCompletion.
Print Assumptions ArithmeticFusedMixedCompletion.complete.
