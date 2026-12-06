(** Numerical data for the actual next observed function and classifier
    after a rank-one hereditary component has completed. The observation may
    use an arbitrarily large output cap. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticAuxiliaryScope
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticNormalEnvironmentBounds ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors
 ArithmeticHereditaryNormal ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticReadbackImageSyntax
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticFusedWorkerStep ArithmeticHereditaryFunctionality ArithmeticTypingFunctionality ArithmeticWorkerBodySiblingOrigin
 ArithmeticWorkerBodyRankOneResult ArithmeticWorkerBodyReserve ArithmeticTermTowerBounds ArithmeticTowerSyntax ArithmeticBoundedDigits.
Module ArithmeticWorkerBodyRankOneOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition scoped G N n v (M:derives G (conditions N)) (nW:derives G (Le n (worker_bound N))) (vW:derives G (Le v (worker_bound N)))
 (normal:derives G (ArithmeticHereditaryNormalSyntax.normal N n v)) : derives G (fact (syntax_table N) (Succ (syntax_bound N)) Scope [n;v]).
Proof.
 eapply (ArithmeticAuxiliaryScope.normal_scope _ true (normal_bound N) (syntax_bound N) (syntax_bound N) (syntax_table N) (normal_table N) (syntax_table N));
 [apply reflexive|exact (original_model _ _ M)|exact (original_model _ _ M)|exact (normal_model _ _ M)|exact normal|].
 eapply transitive;[apply ArithmeticNormalEnvironmentBounds.call_two_mono;[apply successor_right;eapply transitive;[exact nW|apply ArithmeticAdditionCancellation.extend_right]|exact vW]|].
 eapply and_left;eapply and_right;exact (capacities _ _ M).
Defined.
Definition valid N n t u w:=And (fact (syntax_table N) (Succ (syntax_bound N)) Scope [Succ n;t])
 (And (ArithmeticHereditaryNormalSyntax.normal N n u) (And (Le n w) (And (Le t w) (Le u w)))).
Lemma valid_rename N n t u w f : rename_formula f (valid N n t u w)=valid (rename_parameters f N) (rename_term f n) (rename_term f t) (rename_term f u) (rename_term f w).
Proof. unfold valid;cbn [rename_formula];rewrite fact_rename,ArithmeticHereditaryNormalSyntax.normal_rename;reflexivity. Qed.
Definition normal_input G N n t u v w (M:derives G (conditions N)) (B:derives G (valid N n t u w))
 (F:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.SubstituteForm [Succ Zero;Zero;n;t;u;v])) :
 derives G (Le v (ArithmeticWorkerBodyRankOneResult.code w)).
Proof.
 pose proof (ArithmeticHereditaryConstructors.recursive_field _ _ _ ArithmeticHereditaryProgram.SubstituteForm [Succ Zero;Zero;n;t;u;v] 2 F) as nW.
 pose proof (ArithmeticHereditaryConstructors.recursive_field _ _ _ ArithmeticHereditaryProgram.SubstituteForm [Succ Zero;Zero;n;t;u;v] 4 F) as uW.
 pose proof (ArithmeticHereditaryConstructors.recursive_field _ _ _ ArithmeticHereditaryProgram.SubstituteForm [Succ Zero;Zero;n;t;u;v] 5 F) as vW.
 eapply (ArithmeticWorkerBodyRankOneResult.bound _ (syntax_bound N) (syntax_table N) (worker_bound N) (worker_table N) w n t u).
 apply and_intro;[exact (original_model _ _ M)|apply and_intro;[exact (worker_model _ _ M)|]].
 apply and_intro;[eapply and_left;exact B|]. apply and_intro;[eapply (scoped _ N);[exact M|exact nW|exact uW|eapply and_left;eapply and_right;exact B]|].
 apply and_intro;[eapply (scoped _ N);[exact M|exact nW|exact vW|]|ArithmeticWorkerBodyRankOneResult.select_from B || idtac].
 - eapply ArithmeticFactTransport.transport;[|exact (ArithmeticHereditaryNormal.substitute_normal _ N (Succ Zero) Zero n t u v M F (and_left _ _ _ (and_right _ _ _ B)))].
   split;[apply ArithmeticAdditionOrder.left_zero|split;[apply eq_reflexivity|exact tt]].
 - apply and_intro;[ArithmeticWorkerBodyRankOneResult.select_from B|apply and_intro;[ArithmeticWorkerBodyRankOneResult.select_from B|apply and_intro;[ArithmeticWorkerBodyRankOneResult.select_from B|exact F]]].
Defined.
Definition observed G N r n D Ann t C u v V F A
 (M:derives G (conditions N)) (P:derives G (ArithmeticFusedWorkerStep.value N r n D Ann t C u v V))
 (app:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.Apply [Succ r;n;binary TLam Ann t;u;F]))
 (type:derives G (typing N n D F A)) : derives G (And (Eq v F) (Eq V A)).
Proof.
 pose proof (ArithmeticHereditaryFunctionality.apply_unique G (ArithmeticWorkerBodySiblingOrigin.frame N) (Succ r) n _ u v F
  (ArithmeticWorkerBodySiblingOrigin.functional _ _ M) (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ P))) app) as same.
 apply and_intro;[exact same|]. eapply (ArithmeticTypingFunctionality.type_unique G (normal_bound N) (syntax_bound N) (syntax_table N) (normal_table N) n D F V A);
 [exact (original_model _ _ M)|exact (normal_model _ _ M)| |exact type].
 eapply ArithmeticFactTransport.transport;[|eapply and_left;do 3 eapply and_right;exact P].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact same|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition generated G N n D Ann t C u F A w B
 (M:derives G (conditions N)) (BD:derives G (valid N n t u w)) (CD:derives G (valid N n C u w))
 (packet:derives G (ArithmeticFusedWorkerStep.completed N B (Succ Zero) n D Ann t C u))
 (app:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.Apply
  [Succ (Succ Zero);n;binary TLam Ann t;u;F])) (type:derives G (typing N n D F A)) :
 derives G (And (Le F (ArithmeticWorkerBodyRankOneResult.code w)) (Le A (ArithmeticWorkerBodyRankOneResult.code w))).
Proof.
 pose proof (push 2 B G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 B G _ BD) as PB;unfold raise in PB;rewrite valid_rename in PB.
 pose proof (push 2 B G _ CD) as PC;unfold raise in PC;rewrite valid_rename in PC.
 pose proof (push 2 B G _ app) as PA;unfold raise in PA;rewrite ArithmeticHereditaryFacts.fact_rename in PA;cbn [map rename_term] in PA;
 rewrite ArithmeticBinaryConstructors.binary_rename in PA.
 pose proof (push 2 B G _ type) as PY;unfold raise in PY;rewrite typing_rename in PY.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2 B);[|exact packet].
 unfold raise;cbn [rename_formula];rewrite ArithmeticWorkerBodyRankOneResult.code_rename.
 match goal with |-derives (?K::?Ctx) _=>
  pose proof (observed _ (up_parameters 2 N) (Succ Zero) (up 2 n) (up 2 D) (up 2 Ann) (up 2 t) (up 2 C) (up 2 u)
    (Var 1) (Var 0) (up 2 F) (up 2 A) (under _ _ _ PM) (here Ctx K) (under _ _ _ PA) (under _ _ _ PY)) as matched end.
 apply and_intro.
 - eapply left_equality;[eapply and_left;exact matched|]. eapply normal_input;[relax PM|relax PB|eapply and_left;apply here].
 - eapply left_equality;[eapply and_right;exact matched|]. eapply normal_input;[relax PM|relax PC|eapply and_left;eapply and_right;apply here].
Defined.
Lemma price_height : ArithmeticWorkerBodyRankOneResult.height=24.
Proof. vm_compute;reflexivity. Qed.
Definition at_jump G h M b T grade i w J (seg:derives G (ArithmeticTowerSyntax.segment h M b T)) (space:derives G (Le (ArithmeticWorkerBodyReserve.jump grade i) h))
 (entry:derives G (ArithmeticBoundedDigits.digitF T b i w)) (next:derives G (ArithmeticBoundedDigits.digitF T b (ArithmeticWorkerBodyReserve.jump grade i) J)) :
 derives G (Le (ArithmeticWorkerBodyRankOneResult.code w) J).
Proof. eapply (ArithmeticWorkerBodyReserve.grow _ h M b T grade i w);[exact seg|exact space|exact entry|exact next|].
 eapply transitive;[apply ArithmeticWorkerBodyRankOneResult.tower_bound|apply ArithmeticTermTowerBounds.height_monotone;rewrite price_height;lia]. Defined.
End ArithmeticWorkerBodyRankOneOrigin.
Print Assumptions ArithmeticWorkerBodyRankOneOrigin.normal_input.
Print Assumptions ArithmeticWorkerBodyRankOneOrigin.generated.
Print Assumptions ArithmeticWorkerBodyRankOneOrigin.at_jump.
