(** Recover ORIGINAL lambda rank bounds from the actual classified target
    product. The smaller original observer needs no whole-classifier sort. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedProductGrades ArithmeticFusedReturnedProduct ArithmeticFusedReturnedOrigin ArithmeticFusedLambdaComponents ArithmeticWorkerBodyParallelResetGrade
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameProvider
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroHead ArithmeticHereditaryNormal ArithmeticHereditaryProgram ArithmeticRelativeModelCarrier ArithmeticNormalizedProgram ArithmeticFactTransport.
Module ArithmeticFusedLambdaRankRecovery.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation lam:=(ArithmeticCheckerProgram.binary TLam).
Local Abbreviation pi:=(ArithmeticCheckerProgram.binary TPi).
Local Abbreviation ext:=(ArithmeticCheckerProgram.binary GExtend).
Local Abbreviation grades:=ArithmeticFusedReturnedProduct.grades.
Local Abbreviation bounds:=ArithmeticTypedProductGrades.bounds.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let A:=constr:(and_right _ _ _ H) in field A].
Definition target_bounds G J n D X Z a av b bv r (MJ:derives G (conditions J))
 (NX:derives G (ArithmeticHereditaryNormalSyntax.normal J n X))
 (GR:derives G (grades J n D X Z a av b bv))
 (CL:derives G (ArithmeticTypedEnvironmentSyntax.classified J r n D (pi X Z))):derives G (bounds av bv r).
Proof.
 pose (L:=ArithmeticTypedEnvironmentSyntax.range J).
 pose proof (push 2 L G _ MJ) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 L G _ NX) as PN;unfold raise in PN;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in PN.
 pose proof (push 2 L G _ GR) as PG;unfold raise in PG;rewrite ArithmeticFusedReturnedProduct.grades_ren in PG.
 eapply (eliminate 2 L);[|exact CL];unfold raise;rewrite ArithmeticTypedProductGrades.bounds_rename.
 pose (J':=up_parameters 2 J).
 eapply (ArithmeticTypedProductGrades.rank_bound _ (up 2 av) (up 2 bv) (Var 0) (up 2 r)).
 - eapply (ArithmeticTypedProductGrades.product_bounds _ (normal_bound J') (syntax_bound J') (syntax_table J') (normal_table J')
   (up 2 n) (up 2 D) (up 2 X) (up 2 Z) (up 2 a) (up 2 b) (Var 1) (up 2 av) (up 2 bv) (Var 0));
   [exact (original_model _ J' (under _ _ _ PM))|exact (normal_model _ J' (under _ _ _ PM))|apply under;exact PN|
   apply under;eapply and_left;eapply and_left;exact PG|apply under;eapply and_left;eapply and_right;exact PG|
   apply under;eapply and_right;eapply and_left;exact PG|apply under;eapply and_right;eapply and_right;exact PG|
   eapply and_left;apply here|].
   match goal with |-derives (?A::?Ctx) _=>pose proof (and_right _ _ _ (and_right _ _ _ (here Ctx A))) as TY end.
   unfold up in TY;rewrite ArithmeticBinaryConstructors.binary_rename in TY;exact TY.
 - eapply and_left;eapply and_right;apply here.
Defined.
Definition source_fields G O J k C ann body B Cod a av b bv n D X Z r
 (OLD:derives G (ArithmeticFusedLambdaComponents.fields O k C ann body B Cod a av b bv))
 (MJ:derives G (conditions J)) (NX:derives G (ArithmeticHereditaryNormalSyntax.normal J n X))
 (GR:derives G (grades J n D X Z a av b bv))
 (CL:derives G (ArithmeticTypedEnvironmentSyntax.classified J r n D (pi X Z))):
 derives G (ArithmeticWorkerBodyParallelResetGrade.fields O k C ann body B r Cod a av b bv).
Proof.
 pose proof (target_bounds G J n D X Z a av b bv r MJ NX GR CL) as HB.
 unfold ArithmeticWorkerBodyParallelResetGrade.fields;do 5 (apply and_intro;[field OLD|]);apply and_intro;[exact HB|].
 do 2 (apply and_intro;[field OLD|]);field OLD.
Defined.
(** A derived zero frame, without imposing a particular prefix selector. *)
Record frame G F v k C:Type:=Frame {
 models:ArithmeticFusedZeroFrameLeaves.ready G F;
 provider:ArithmeticFusedZeroFrameProvider.provider G F;
 capacity:derives G (Le (ArithmeticFusedZeroFrameBounds.data F) (ArithmeticFusedZeroFrameSyntax.box F));
 bounded:forall l,l<15->derives G (Le (v l) (ArithmeticFusedZeroFrameSyntax.box F));
 current:derives G (ArithmeticFusedZeroFrameSyntax.state F v k C)}.
Arguments models {G F v k C} _ _.
Arguments provider {G F v k C} _.
Arguments capacity {G F v k C} _.
Arguments bounded {G F v k C} _ _ _.
Arguments current {G F v k C} _.
Definition transfer G K f (mv:ArithmeticFusedZeroFrameWitnesses.move G K f) F v k C (H:frame G F v k C):
 frame K (ArithmeticFusedZeroFrameSyntax.rename_family f F) (fun i=>rename_term f (v i)) (rename_term f k) (rename_term f C).
Proof. constructor.
 - exact (ArithmeticFusedZeroFrameWitnesses.ready_at G K f mv F (models H)).
 - exact (ArithmeticFusedZeroFrameProvider.next G K f mv F (provider H)).
 - pose proof (mv _ (capacity H)) as HC;cbn [rename_formula] in HC;
   rewrite ArithmeticFusedZeroFrameLeaves.data_rename in HC;exact HC.
 - intros l HL;exact (mv _ (bounded H l HL)).
 - rewrite <-ArithmeticFusedZeroFrameActions.state_ren;exact (mv _ (current H)).
Defined.
Definition layout_frame G O S w v k C (H:ArithmeticFusedReturnedOrigin.frame_scoped G O S w v k C):
 frame G (ArithmeticFusedZeroFrameProvider.layout O S w) v k C.
Proof. constructor.
 - exact (ArithmeticFusedReturnedOrigin.models H).
 - exact (ArithmeticFusedZeroFrameProvider.construct_scoped G O S w (ArithmeticFusedReturnedOrigin.models H) (ArithmeticFusedReturnedOrigin.supply H)).
 - exact (ArithmeticFusedReturnedOrigin.supply H ArithmeticFusedZeroFrameProvider.DataBox).
 - exact (ArithmeticFusedReturnedOrigin.bounded H).
 - exact (ArithmeticFusedReturnedOrigin.current H).
Defined.
Section Frame.
Context (G:list formula) (F:ArithmeticFusedZeroFrameSyntax.family) (v:nat->term) (k C ann body B r X Z:term)
 (H:frame G F v k C).
Let O:=ArithmeticFusedZeroFrameSyntax.origin F.
Let N:=ArithmeticFusedZeroFrameSyntax.terminal F.
Let J:=ArithmeticFusedZeroFrameSyntax.destination F.
Let M:=models H.
Let MT:=M ArithmeticFusedZeroFrameLeaves.terminal_model.
Let MJ:=M ArithmeticFusedZeroFrameLeaves.destination_model.
Variables (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C (lam ann body) B))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O k (lam ann body)))
 (R:derives G (ArithmeticTypedEnvironmentSyntax.replaced N Zero (v 12) (v 14) B (pi X Z)))
 (CL:derives G (ArithmeticTypedEnvironmentSyntax.classified J r (v 12) (v 13) (pi X Z))).
Definition normal_domain_family:derives G (ArithmeticHereditaryNormalSyntax.normal J (v 12) X).
Proof.
 pose proof (ArithmeticFusedZeroFrameLeaves.terminal_cover G F v k C M (current H)) as CV.
 pose proof (ArithmeticFusedZeroFrameBounds.terminal_environment G F v k C (current H) MT CV) as EN.
 pose proof (ArithmeticHereditaryNormal.replace_normal G N Zero (v 12) (v 14) B (pi X Z) MT R (and_right _ _ _ EN)) as NP.
 pose proof (ArithmeticFusedZeroHead.first G N ArithmeticBinaryConstructors.PiNode (v 12) X Z MT NP) as NX.
 eapply (ArithmeticRelativeModelCarrier.two_model_fact G (normal_bound N) (normal_bound J) (syntax_bound N) (syntax_bound J)
 (syntax_table N) (syntax_table J) (normal_table N) (normal_table J) ArithmeticNormalizedProgram.Normal [v 12;X]);
 [exact (M ArithmeticFusedZeroFrameLeaves.terminal_normal)|exact (M ArithmeticFusedZeroFrameLeaves.terminal_syntax)|
 exact (original_model G N MT)|exact (original_model G J MJ)|exact (normal_model G N MT)|exact (normal_model G J MJ)|exact NX].
Defined.
Definition at_fields_family Cod a av b bv (OLD:derives G (ArithmeticFusedLambdaComponents.fields O k C ann body B Cod a av b bv)):
 derives G (ArithmeticWorkerBodyParallelResetGrade.fields O k C ann body B r Cod a av b bv).
Proof.
 assert (TP:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C (lam ann body) (pi ann Cod))).
 { eapply ArithmeticFactTransport.transport;[|exact TY];do 3 (split;[apply eq_reflexivity|]);split;[eapply and_left;exact OLD|exact tt]. }
 assert (RP:derives G (ArithmeticTypedEnvironmentSyntax.replaced N Zero (v 12) (v 14) (pi ann Cod) (pi X Z))).
 { eapply ArithmeticFactTransport.transport;[|exact R];do 3 (split;[apply eq_reflexivity|]);split;[eapply and_left;exact OLD|split;[apply eq_reflexivity|exact tt]]. }
 assert (GO:derives G (grades O k C ann Cod a av b bv)).
 { unfold ArithmeticFusedReturnedProduct.grades;apply and_intro;apply and_intro;field OLD. }
 pose proof (ArithmeticFusedReturnedProduct.from_lambda_family G F v k C ann Cod body a av b bv X Z M
 (provider H) (capacity H) (bounded H) (current H)
 TP NF ltac:(field OLD) GO RP) as GJ.
 exact (source_fields G O J k C ann body B Cod a av b bv (v 12) (v 13) X Z r OLD MJ normal_domain_family GJ CL).
Defined.
End Frame.
Definition recover_family G F v k C ann body B r X Z (H:frame G F v k C)
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing (ArithmeticFusedZeroFrameSyntax.origin F) k C (lam ann body) B))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal (ArithmeticFusedZeroFrameSyntax.origin F) k (lam ann body)))
 (R:derives G (ArithmeticTypedEnvironmentSyntax.replaced (ArithmeticFusedZeroFrameSyntax.terminal F) Zero (v 12) (v 14) B (pi X Z)))
 (CL:derives G (ArithmeticTypedEnvironmentSyntax.classified (ArithmeticFusedZeroFrameSyntax.destination F) r (v 12) (v 13) (pi X Z))):
 derives G (ArithmeticWorkerBodyParallelResetGrade.exposed (ArithmeticFusedZeroFrameSyntax.origin F) k C ann body B r).
Proof.
 pose (O:=ArithmeticFusedZeroFrameSyntax.origin F);pose (g:=fun i=>5+i).
 pose proof (push 5 (normal_bound O) G _ TY) as PT;unfold raise in PT;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in PT.
 pose proof (push 5 (normal_bound O) G _ NF) as PN;unfold raise in PN;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in PN.
 pose proof (push 5 (normal_bound O) G _ R) as PR;unfold raise in PR;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename,ArithmeticBinaryConstructors.binary_rename in PR.
 pose proof (push 5 (normal_bound O) G _ CL) as PC;unfold raise in PC;rewrite ArithmeticTypedEnvironmentSyntax.classified_rename,ArithmeticBinaryConstructors.binary_rename in PC.
 eapply (eliminate 5 (normal_bound O));[|exact (ArithmeticFusedLambdaComponents.expose G O k C ann body B
 (models H ArithmeticFusedZeroFrameLeaves.origin_model) TY NF)].
 unfold raise;rewrite ArithmeticWorkerBodyParallelResetGrade.exposed_rename.
 match goal with |-derives (?A::?Ctx) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 5 (normal_bound O) G A);
 pose (HH:=transfer G (A::Ctx) g mv F v k C H) end.
 eapply (ArithmeticWorkerBodyParallelResetGrade.expose_intro _ (up_parameters 5 O) (up 5 k) (up 5 C) (up 5 ann) (up 5 body) (up 5 B) (up 5 r)
 (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
 - intros [|[|[|[|[|j]]]]] hj;cbn [nth];try lia;apply under;eapply (ArithmeticClauseAssignments.variable_bound 5 (normal_bound O) G);lia.
 - eapply (at_fields_family _ (ArithmeticFusedZeroFrameSyntax.rename_family g F) (fun i=>up 5 (v i))
   (up 5 k) (up 5 C) (up 5 ann) (up 5 body) (up 5 B) (up 5 r) (up 5 X) (up 5 Z) HH
   (under _ _ _ PT) (under _ _ _ PN) (under _ _ _ PR) (under _ _ _ PC) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));apply here.
Defined.
Definition at_fields G O S w v k C ann body B r X Z
 (H:ArithmeticFusedReturnedOrigin.frame_scoped G O S w v k C)
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C (lam ann body) B))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O k (lam ann body)))
 (R:derives G (ArithmeticTypedEnvironmentSyntax.replaced (ArithmeticFusedZeroFrameSyntax.terminal (ArithmeticFusedZeroFrameProvider.layout O S w)) Zero (v 12) (v 14) B (pi X Z)))
 (CL:derives G (ArithmeticTypedEnvironmentSyntax.classified (ArithmeticFusedZeroFrameSyntax.destination (ArithmeticFusedZeroFrameProvider.layout O S w)) r (v 12) (v 13) (pi X Z)))
 Cod a av b bv (OLD:derives G (ArithmeticFusedLambdaComponents.fields O k C ann body B Cod a av b bv)):
 derives G (ArithmeticWorkerBodyParallelResetGrade.fields O k C ann body B r Cod a av b bv).
Proof. exact (at_fields_family G (ArithmeticFusedZeroFrameProvider.layout O S w) v k C ann body B r X Z
 (layout_frame G O S w v k C H) TY NF R CL Cod a av b bv OLD). Defined.
Definition recover G O S w v k C ann body B r X Z
 (H:ArithmeticFusedReturnedOrigin.frame_scoped G O S w v k C)
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C (lam ann body) B))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O k (lam ann body)))
 (R:derives G (ArithmeticTypedEnvironmentSyntax.replaced
 (ArithmeticFusedZeroFrameSyntax.terminal (ArithmeticFusedZeroFrameProvider.layout O S w)) Zero (v 12) (v 14) B (pi X Z)))
 (CL:derives G (ArithmeticTypedEnvironmentSyntax.classified
 (ArithmeticFusedZeroFrameSyntax.destination (ArithmeticFusedZeroFrameProvider.layout O S w)) r (v 12) (v 13) (pi X Z))):
 derives G (ArithmeticWorkerBodyParallelResetGrade.exposed O k C ann body B r).
Proof. exact (recover_family G (ArithmeticFusedZeroFrameProvider.layout O S w) v k C ann body B r X Z
 (layout_frame G O S w v k C H) TY NF R CL). Defined.
End ArithmeticFusedLambdaRankRecovery.
Print Assumptions ArithmeticFusedLambdaRankRecovery.target_bounds.
Print Assumptions ArithmeticFusedLambdaRankRecovery.at_fields.
Print Assumptions ArithmeticFusedLambdaRankRecovery.recover.
Print Assumptions ArithmeticFusedLambdaRankRecovery.recover_family.
