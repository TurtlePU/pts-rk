(** All dynamically lifted environments of a binder run can be read by one
    terminal worker. The promotion is covariant on the actual least facts
    and keeps both entry witnesses at their original data bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedBlockMapping ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedDestinationCarriers ArithmeticJointEnvironment
 ArithmeticJointWorkerState ArithmeticJointWorkerReserve ArithmeticSupportedLiftReserve ArithmeticTypedModelSyntax ArithmeticTypedModels
 ArithmeticSupportedEnvironmentFrame ArithmeticSupportedEnvironmentInterpretation ArithmeticSupportedLiftResult
 ArithmeticLiftedEnvironmentSyntax.
Module ArithmeticFusedTerminalEnvironment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.

Definition covers N T:=And (Le (syntax_bound N) (syntax_bound T)) (And (Le (worker_bound N) (worker_bound T))
 (And (Le (normal_bound N) (normal_bound T)) (Le (entry_bound N) (entry_bound T)))).
Lemma covers_rename N T f : rename_formula f (covers N T)=covers (rename_parameters f N) (rename_parameters f T).
Proof. reflexivity. Qed.
Definition witness G P N T Q L r k C n D E i A (MN:derives G (conditions N)) (MT:derives G (conditions T))
 (HC:derives G (covers N T)) (HE:derives G (ArithmeticJointEnvironment.witness P N Q L r k C n D E i A)) :
 derives G (ArithmeticJointEnvironment.witness P T Q L r k C n D E i A).
Proof.
 pose proof (push 2 L G _ MN) as PN;unfold raise in PN;rewrite conditions_rename in PN.
 pose proof (push 2 L G _ MT) as PT;unfold raise in PT;rewrite conditions_rename in PT.
 pose proof (push 2 L G _ HC) as PC;unfold raise in PC;rewrite covers_rename in PC.
 unfold ArithmeticJointEnvironment.witness in *;eapply ArithmeticBoundedBlockMapping.map_block;[|exact HE].
 unfold ArithmeticJointEnvironment.value.
 apply and_intro.
 - eapply (ArithmeticTypedDestinationCarriers.worker _ (up_parameters 2 N) (up_parameters 2 T)
   ArithmeticHereditaryProgram.EnvGet [up 2 E;up 2 i;Var 1]);
   [apply under;exact PN|apply under;exact PT|apply under;eapply and_left;exact PC|
    apply under;eapply and_left;eapply and_right;exact PC|eapply and_left;apply here].
 - apply and_intro;[|do 2 eapply and_right;apply here].
   eapply (ArithmeticTypedDestinationCarriers.worker _ (up_parameters 2 N) (up_parameters 2 T)
   ArithmeticHereditaryProgram.Replace [up 2 r;up 2 n;up 2 E;up 2 A;Var 0]);
   [apply under;exact PN|apply under;exact PT|apply under;eapply and_left;exact PC|
    apply under;eapply and_left;eapply and_right;exact PC|eapply and_left;eapply and_right;apply here].
Defined.
Definition environment G P N T Q L r k C n D E (MN:derives G (conditions N)) (MT:derives G (conditions T))
 (HC:derives G (covers N T)) (HE:derives G (ArithmeticJointEnvironment.environment P N Q L r k C n D E)) :
 derives G (ArithmeticJointEnvironment.environment P T Q L r k C n D E).
Proof.
 apply and_intro.
 - eapply (ArithmeticTypedDestinationCarriers.worker G N T ArithmeticHereditaryProgram.EnvScope [n;k;E]);
   [exact MN|exact MT|eapply and_left;exact HC|eapply and_left;eapply and_right;exact HC|eapply and_left;exact HE].
 - apply and_intro.
   + eapply (ArithmeticTypedDestinationCarriers.normal_environment G N T n E);
     [exact MN|exact MT|eapply and_left;exact HC|eapply and_left;do 2 eapply and_right;exact HC|
      do 3 eapply and_right;exact HC|eapply and_left;eapply and_right;exact HE].
   + pose proof (push 2 (syntax_bound P) G _ MN) as PN;unfold raise in PN;rewrite conditions_rename in PN.
     pose proof (push 2 (syntax_bound P) G _ MT) as PT;unfold raise in PT;rewrite conditions_rename in PT.
     pose proof (push 2 (syntax_bound P) G _ HC) as PC;unfold raise in PC;rewrite covers_rename in PC.
     pose proof (push 2 (syntax_bound P) G _ HE) as PE;unfold raise in PE;rewrite ArithmeticJointEnvironment.environment_rename in PE.
     unfold ArithmeticJointEnvironment.entries;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
     eapply (witness _ _ (up_parameters 2 N));[do 2 apply under;exact PN|do 2 apply under;exact PT|do 2 apply under;exact PC|].
     eapply ArithmeticJointEnvironment.use;[do 2 apply under;exact PE|apply under,here|apply here].
Defined.
Definition seed B b h:=Add (ArithmeticJointWorkerReserve.helper_limit B b h h) (ArithmeticJointWorkerReserve.data_limit b h).
Definition state_covers G N B b h i L C W R M K A
 (HS:derives G (ArithmeticJointWorkerState.state N B b h i L C)) (HW:derives G (Le (seed B b h) W)) :
 derives G (covers N (ArithmeticTypedModelSyntax.instance W R M K A)).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ HS)) as HI.
 pose proof (ArithmeticSupportedLiftReserve.helper_monotone G B b h i h HI) as VH.
 pose proof (ArithmeticJointWorkerState.helpers G N B b h i L C HS) as HH.
 assert (V:derives G (Le (ArithmeticJointWorkerReserve.helper_limit B b h i) W)).
 { eapply transitive;[exact VH|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact HW]]. }
 apply and_intro.
 - eapply transitive;[eapply and_left;exact HH|eapply transitive;[exact V|apply ArithmeticTypedModelSyntax.syntax_cover]].
 - apply and_intro.
   + eapply transitive;[exact (ArithmeticJointWorkerReserve.field_limit G b i h L (worker_bound N) HI
     (ArithmeticJointWorkerState.logarithm G N B b h i L C HS) (ArithmeticJointWorkerState.worker G N B b h i L C HS))|].
     eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact HW].
   + apply and_intro.
     * eapply transitive;[eapply and_left;eapply and_right;exact HH|eapply transitive;[exact V|apply ArithmeticTypedModelSyntax.normal_cover]].
     * eapply transitive;[do 2 eapply and_right;exact HH|eapply transitive;[exact V|apply ArithmeticTypedModelSyntax.entry_cover]].
Defined.

Definition lifted G S P Q N J U r m C n D d k E l F A T Z Y
 (MN:derives G (conditions N)) (MJ:derives G (conditions J)) (HC:derives G (covers N J))
 (HF:derives G (ArithmeticSupportedEnvironmentFrame.frame S P Q J U m C n D (Succ d)
   (Succ k) (binary GExtend E A) (Succ l) (binary GExtend F T)))
 (HP:derives G (ArithmeticSupportedLiftResult.point S P Q N U r m C n D d k E l F A T Z Y)) :
 derives G (And (ArithmeticSupportedLiftResult.shifted J Z Y)
 (ArithmeticJointEnvironment.environment S J J U r (Succ k) (binary GExtend E A)
  (Succ l) (binary GExtend F T) (ArithmeticLiftedEnvironmentSyntax.lifted Y))).
Proof.
 apply and_intro.
 - eapply (ArithmeticTypedDestinationCarriers.worker G N J ArithmeticHereditaryProgram.EnvShift [Z;Y]);
   [exact MN|exact MJ|eapply and_left;exact HC|eapply and_left;eapply and_right;exact HC|eapply and_left;exact HP].
 - eapply (environment _ _ N);[exact MN|exact MJ|exact HC|].
   eapply ArithmeticSupportedEnvironmentInterpretation.environment;[exact HF|eapply and_right;exact HP].
Defined.
End ArithmeticFusedTerminalEnvironment.
Print Assumptions ArithmeticFusedTerminalEnvironment.environment.
Print Assumptions ArithmeticFusedTerminalEnvironment.state_covers.
Print Assumptions ArithmeticFusedTerminalEnvironment.lifted.
