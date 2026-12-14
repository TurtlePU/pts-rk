(** Identify the returned classifier directly from the remembered product
    and the source application's dependent substitution/readback. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticSupportedLiftResult ArithmeticElementaryNaturalityResult
 ArithmeticFusedSpineBinder ArithmeticFusedFlatLift ArithmeticFusedIndexedNestedClassifierRead ArithmeticFusedCapturedMemory
 ArithmeticFusedCapturedSlotOriginReturn ArithmeticWorkerBodyParallelResetGrade.
Module ArithmeticFusedIndexedNestedClassifier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module R:=ArithmeticFusedIndexedNestedClassifierRead.ArithmeticFusedIndexedNestedClassifierRead.
Module N:=ArithmeticElementaryNaturalityResult.ArithmeticElementaryNaturalityResult.
Local Abbreviation rn:=rename_term. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation ext:=(binary GExtend).
Local Ltac field a:=first [exact a|exact (and_left _ _ _ a)|let b:=constr:(and_right _ _ _ a) in field b].
Definition inputs K J L Rt Nt n E ann B X Y U Z V:=And (R.models J L Rt Nt) (And (conditions K)
 (And (replaced K Zero n E (pi ann B) (pi X Y)) (And (replaced K Zero n (ext E U) B Z)
 (And (nf J n Z) (N.result L Rt L Nt n U Y V))))).
Lemma inputs_ren K J L Rt Nt n E ann B X Y U Z V f:rename_formula f (inputs K J L Rt Nt n E ann B X Y U Z V)=
 inputs (rename_parameters f K)(rename_parameters f J)(rn f L)(rn f Rt)(rn f Nt)(rn f n)(rn f E)(rn f ann)(rn f B)
 (rn f X)(rn f Y)(rn f U)(rn f Z)(rn f V).
Proof. unfold inputs;cbn [rename_formula];rewrite R.models_ren,conditions_rename,!replaced_rename,!ArithmeticBinaryConstructors.binary_rename,
 ArithmeticHereditaryNormalSyntax.normal_rename,N.result_rename;reflexivity. Qed.
Definition with_shift G K J L Rt Nt n E F ann B X Y U Z V (d:derives G (inputs K J L Rt Nt n E ann B X Y U Z V))
 (sh:derives G (ArithmeticSupportedLiftResult.shifted K E F)):derives G (Eq Z V).
Proof.
 pose (parts:=ArithmeticFusedSpineBinder.children G K false Zero n E F ann B X Y (ltac:(field d)) sh (ltac:(field d))).
 eapply (R.compare G K J L Rt Nt n E F B Y U Z V);[|field d].
 unfold R.body;repeat first [field d|exact sh|exact (and_right _ _ _ parts)|apply and_intro].
Defined.
Definition from_lift G K J L Rt Nt n E ann B X Y U Z V (d:derives G (inputs K J L Rt Nt n E ann B X Y U Z V))
 (lift:derives G (ArithmeticFusedFlatLift.lift K E)):derives G (Eq Z V).
Proof.
 pose proof (renaming _ _ Datatypes.S d) as dd;rewrite inputs_ren in dd.
 eapply ex_elim;[exact lift|]. unfold shift_formula;cbn [rename_formula].
 eapply (with_shift _ (rename_parameters Datatypes.S K) (rename_parameters Datatypes.S J)(shift_term L)(shift_term Rt)(shift_term Nt)(shift_term n)
 (shift_term E)(Var 0)(shift_term ann)(shift_term B)(shift_term X)(shift_term Y)(shift_term U)(shift_term Z)(shift_term V)).
 - apply under;exact dd.
 - eapply and_right;apply here.
Defined.
Definition captured G O K J P Q W m q q' tick seed g k C E n D ann t T returned r B a av b bv X Y u x Z V L Rt Nt
 (mk:derives G (conditions K)) (model:derives G (R.models J L Rt Nt))
 (old:derives G (ArithmeticFusedCapturedMemory.origin_point O K P Q m tick n D returned (pi X Y) q k C E (lam ann t) T))
 (formed:derives G (ArithmeticWorkerBodyParallelResetGrade.fields O k C ann t T r B a av b bv))
 (ret:derives G (ArithmeticFusedCapturedSlotOriginReturn.returned O K J P Q W m q' tick seed g (Succ k)(ext C ann)n D (ext E u)t B b r x Z))
 (square:derives G (N.result L Rt L Nt n u Y V)):derives G (Eq Z V).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ ret)))) as rows.
 pose proof (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ ret)))) as sorted.
 eapply (from_lift G K J L Rt Nt n E ann B X Y u Z V).
 - unfold inputs;apply and_intro;[exact model|apply and_intro;[exact mk|apply and_intro]].
   + assert (prod:derives G (replaced K Zero n E T (pi X Y))) by (field old).
     eapply ArithmeticFactTransport.transport;[|exact prod].
     repeat first [split|apply eq_reflexivity|exact (and_left _ _ _ formed)|exact tt].
   + apply and_intro;[field rows|apply and_intro;[field sorted|exact square]].
 - eapply (ArithmeticFusedFlatLift.binder G K Zero n E ann t returned mk);field old.
Defined.
End ArithmeticFusedIndexedNestedClassifier.
Print Assumptions ArithmeticFusedIndexedNestedClassifier.captured.
