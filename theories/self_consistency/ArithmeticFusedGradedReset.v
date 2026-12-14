(** A returned functional head at any successor rank supplies the ordinary
    single-substitution environment for its next (possibly functional)
    argument at the strictly lower rank. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFormulaActions
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSingleSetup ArithmeticIdentityReplaceSetup
 ArithmeticFusedBetaReset ArithmeticFusedFlatGrades ArithmeticFusedReturnedOrigin ArithmeticFusedSpineOrigin ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureWorldEnvironment ArithmeticFusedZeroHead ArithmeticBinaryConstructors ArithmeticTypedLambdaBody ArithmeticTypedReplacementSyntax ArithmeticNormalizedProgram ArithmeticTypedLiftSetup ArithmeticWorkerBodyParallelRoot.
From PTSrk.SelfConsistency Require Import ArithmeticFusedWorkerRow ArithmeticFusedWorkerStep ArithmeticInductionSyntax ArithmeticFusedDataEnvironment ArithmeticTypingContext ArithmeticTypedSingleOperations ArithmeticNormalizedFacts ArithmeticBinaryConstructors.
Module ArithmeticFusedGradedReset.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation single:=ArithmeticTypedSingleSetup.source.
Local Abbreviation model:=ArithmeticTypedSingleSetup.conditions.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation limit H:=(ArithmeticIdentityReplaceSetup.syntax_bound (ArithmeticTypedSingleSetup.identity H)).
Local Abbreviation newenv:=ArithmeticFusedBetaReset.result.
Local Abbreviation grades:=ArithmeticFusedFlatGrades.bounded.
Local Abbreviation origin:=ArithmeticFusedReturnedOrigin.origin.
Local Abbreviation pi:=(binary TPi).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Definition reset G H q n D A u (M:derives G (model H)) (C:derives G (classified (single H) q n D A)) (NA:derives G (nf (single H) n A))
 (TU:derives G (typing (single H) n D u A)) (NU:derives G (nf (single H) n u)) (R:derives G (Le q (limit H))):derives G (newenv H q n D A u).
Proof.
 pose (w:=range (single H));pose proof (push 2 w G _ M) as mm;unfold raise in mm;rewrite ArithmeticTypedSingleSetup.conditions_rename in mm.
 pose proof (push 2 w G _ NA) as na;unfold raise in na;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in na.
 pose proof (push 2 w G _ NU) as nu;unfold raise in nu;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nu.
 pose proof (push 2 w G _ TU) as tu;unfold raise in tu;rewrite typing_rename in tu.
 pose proof (push 2 w G _ R) as rr;unfold raise in rr;cbn [rename_formula] in rr.
 eapply (eliminate 2 w);[|exact C];unfold raise;rewrite ArithmeticFusedBetaReset.result_rename.
 eapply (ArithmeticFusedBetaReset.construct_guarded _ (ArithmeticTypedSingleSetup.up_parameters 2 H)(up 2 q)(up 2 n)(up 2 D)(up 2 A)(up 2 u)(Var 1)(Var 0)).
 - apply under;exact mm.
 - do 2 eapply and_right;apply here.
 - apply under;exact na.
 - apply under;exact tu.
 - apply under;exact nu.
 - eapply and_left;apply here.
 - apply imp_intro,under;eapply and_left;eapply and_right;apply here.
 - apply under;exact rr.
Qed.
Definition domain G O Q k C n D A B X Z q r (W:derives G (grades O Q k C n D A B X Z q r)):derives G (classified Q q n D X).
Proof. eapply (eliminate 2 (syntax_bound O));[|exact W];unfold raise;rewrite classified_rename;eapply and_left;apply here. Qed.
Theorem returned G H O k C n D A B X Z r q t T u 
 (F:derives G (origin O (single H) k C n D t T r X Z)) (P:derives G (Eq T (pi A B))) (L:derives G (Le r (Succ q)))
 (M:derives G (model H)) (NX:derives G (nf (single H) n X)) (TU:derives G (typing (single H) n D u X))
 (NU:derives G (nf (single H) n u)) (R:derives G (Le q (limit H))):
 derives G (And (grades O (single H) k C n D A B X Z q r) (newenv H q n D X u)).
Proof.
 pose proof (ArithmeticFusedFlatGrades.descent G O (single H) k C n D A B X Z q r t T F P L) as g.
 apply and_intro;[exact g|exact (reset G H q n D X u M (domain _ _ _ _ _ _ _ _ _ _ _ _ _ g) NX TU NU R)].
Qed.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation next:=ArithmeticTypedSingleSetup.new_source.
Local Abbreviation point P Q p k C n D E a b x V:=(ArithmeticTypedReplacementSyntax.point P Q (worker_bound Q)(worker_table Q) p k C n D E a b x V).
Definition stage H q n D X v Z u:=And (typing (next H)(Succ n)(ext D X) v Z) (And (nf (next H)(Succ n) v)
 (And (nf (next H)(Succ n) Z) (newenv H q n D X u))).
Theorem computed G H O P k C n D A B X Z r q t T u v d E k0 C0 f F s S p 
 (F0:derives G (origin O (single H) k C n D t T r X Z)) (O0:derives G (Eq T (pi A B))) (L:derives G (Le r (Succ q)))
 (M:derives G (model H)) (R:derives G (Le q (limit H)))
 (op:derives G (point P (single H) p k0 C0 n D E f F (lam X v)(pi X Z)))
 (arg:derives G (point P (single H) d k0 C0 n D E s S u X)):
 derives G (And (grades O (single H) k C n D A B X Z q r) (stage H q n D X v Z u)).
Proof.
 pose (Q:=single H). pose proof (ArithmeticTypedLiftSetup.source_model G (ArithmeticTypedSingleSetup.lift_setup H) (ArithmeticTypedSingleSetup.models G H M)) as mq.
 assert (tf:derives G (typing Q n D (lam X v)(pi X Z))) by (get op).
 assert (nf0:derives G (nf Q n (lam X v))) by (get op).
 pose proof (ArithmeticFusedZeroHead.children G Q ArithmeticBinaryConstructors.LamNode n X v mq nf0) as kids.
 pose proof (ArithmeticTypedLambdaBody.body G _ _ _ _ n D X v X Z (normal_model _ _ mq) (and_left _ _ _ kids) tf) as bind.
 pose proof (returned G H O k C n D A B X Z r q t T u F0 O0 L M (and_left _ _ _ kids) ltac:(get arg) ltac:(get arg) R) as rec0.
 apply and_intro;[get rec0|]. unfold stage;apply and_intro;[exact (ArithmeticFusedBetaReset.source_fact G H ArithmeticNormalizedProgram.Typing [Succ n;ext D X;v;Z] M (and_right _ _ _ bind))|apply and_intro].
 - exact (ArithmeticFusedBetaReset.source_fact G H ArithmeticNormalizedProgram.Normal [Succ n;v] M (and_right _ _ _ kids)).
 - apply and_intro;[exact (ArithmeticFusedBetaReset.source_fact G H ArithmeticNormalizedProgram.Normal [Succ n;Z] M (ArithmeticWorkerBodyParallelRoot.codomain G Q n D X v X Z mq tf))|get rec0].
Qed.
Local Abbreviation dst:=ArithmeticTypedSingleSetup.target.
Local Abbreviation prior H J B q:=(ArithmeticInductionSyntax.before (ArithmeticFusedWorkerRow.property (next H)(dst H) J B)(Succ q)).
Local Abbreviation completed:=ArithmeticFusedWorkerStep.completed.
Definition execute G H J B q n D Ann t A C U (IH:derives G (prior H J B q)) (HM:derives G (model H))
 (HG:derives G (ArithmeticFusedWorkerStep.guards (dst H) B q n Ann t C U)) (HR:derives G (ArithmeticFusedWorkerStep.reset_room (dst H) B q n D t C U))
 (BL:derives G (Le (ArithmeticFusedDataEnvironment.limit n D A U) J)) (BF:derives G (And (Le t J) (Le C J)))
 (TU:derives G (typing (single H) n D U A)) (HL:derives G (stage H q n D A t C U)):derives G (completed (dst H) B q n D Ann t C U).
Proof.
 pose proof (ArithmeticFusedWorkerRow.predecessor G _ _ J B q IH) as IR.
 pose proof (ArithmeticTypedLiftSetup.new_target_model G (ArithmeticTypedSingleSetup.lift_setup H)
  (ArithmeticTypedSingleSetup.models G H HM)) as MN.
 pose proof (ArithmeticTypingContext.typing_context G _ _ _ _ n D U A
  (normal_model G (ArithmeticTypedSingleSetup.target H) MN) (ArithmeticTypedSingleOperations.target_typing G H n D U A HM TU)) as WD.
 pose (K:=HL).
 pose proof (and_left _ _ _ K) as HT. pose proof (and_left _ _ _ (and_right _ _ _ K)) as HN.
 pose proof (renaming _ _ Datatypes.S IR) as PI;rewrite ArithmeticFusedWorkerRow.row_rename in PI.
 pose proof (renaming _ _ Datatypes.S MN) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HG) as PG;rewrite ArithmeticFusedWorkerStep.guards_rename in PG.
 pose proof (renaming _ _ Datatypes.S HR) as PR;rewrite ArithmeticFusedWorkerStep.reset_room_rename in PR.
 pose proof (renaming _ _ Datatypes.S BF) as PF;cbn [rename_formula] in PF.
 pose proof (renaming _ _ Datatypes.S BL) as PB;cbn [rename_formula] in PB;rewrite ArithmeticFusedDataEnvironment.limit_rename in PB.
 pose proof (renaming _ _ Datatypes.S HT) as PT;rewrite typing_rename,ArithmeticBinaryConstructors.binary_rename in PT;cbn [rename_term] in PT.
 pose proof (renaming _ _ Datatypes.S HN) as PN;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in PN;cbn [rename_term] in PN.
 pose proof (renaming _ _ Datatypes.S WD) as PW;rewrite ArithmeticNormalizedFacts.fact_rename in PW;cbn [map rename_term] in PW.
 eapply ex_elim;[exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ K)))|].
 unfold shift_formula;rewrite ArithmeticFusedWorkerStep.completed_rename.
 eapply (ArithmeticFusedWorkerStep.with_environment _ (rename_parameters Datatypes.S (ArithmeticTypedSingleSetup.new_source H)) _
    (shift_term J) _ _ _ _ _ _ (shift_term A) _ (binary GExtend (Var 0) (shift_term U)) _ _);
 [apply under;exact PI|apply under;exact PM|apply under;exact PG|apply and_intro;[apply under;exact PB|apply under;exact PF]|eapply ArithmeticFusedWorkerStep.concrete_room;[apply under;exact PR|eapply and_left;eapply and_right;apply here]|apply under;exact PT|
  apply under;exact PN|apply under;exact PW|eapply and_left;do 2 eapply and_right;apply here|
  do 3 eapply and_right;apply here].
Qed.
Theorem successor G H O P k C n D A B X Z r q t T u v d E k0 C0 f F s S p J B0 
 (F0:derives G (origin O (single H) k C n D t T r X Z)) (O0:derives G (Eq T (pi A B))) (L:derives G (Le r (Succ q)))
 (M:derives G (model H)) (R:derives G (Le q (limit H)))
 (op:derives G (point P (single H) p k0 C0 n D E f F (lam X v)(pi X Z)))
 (arg:derives G (point P (single H) d k0 C0 n D E s S u X))
 (IH:derives G (prior H J B0 q)) (HG:derives G (ArithmeticFusedWorkerStep.guards (dst H) B0 q n X v Z u))
 (HR:derives G (ArithmeticFusedWorkerStep.reset_room (dst H) B0 q n D v Z u))
 (BL:derives G (Le (ArithmeticFusedDataEnvironment.limit n D X u) J)) (BF:derives G (And (Le v J)(Le Z J))):
 derives G (And (grades O (single H) k C n D A B X Z q r) (completed (dst H) B0 q n D X v Z u)).
Proof.
 pose proof (computed G H O P k C n D A B X Z r q t T u v d E k0 C0 f F s S p F0 O0 L M R op arg) as lower.
 apply and_intro;[get lower|]. exact (execute G H J B0 q n D X v X Z u IH M HG HR BL BF ltac:(get arg) (and_right _ _ _ lower)).
Qed.
End ArithmeticFusedGradedReset.
Print Assumptions ArithmeticFusedGradedReset.successor.
