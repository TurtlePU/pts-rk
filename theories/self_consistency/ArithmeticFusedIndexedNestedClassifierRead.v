(** A returned classifier is normal in the high observer. Compare it with
    the actual dependent readback by opening the low substitution receipt. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticSupportedLiftResult ArithmeticFactTransport ArithmeticFormulaActions ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticNormalReadIdentity ArithmeticReadbackWitness ArithmeticElementaryNaturalityResult ArithmeticRelativeModelCarrier ArithmeticFusedIndexedNestedRawClassifier.
Module ArithmeticFusedIndexedNestedClassifierRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module A:=ArithmeticFusedIndexedNestedRawClassifier.ArithmeticFusedIndexedNestedRawClassifier.
Module N:=ArithmeticElementaryNaturalityResult.ArithmeticElementaryNaturalityResult.
Local Abbreviation rn:=rename_term. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ext:=(binary GExtend). Local Abbreviation fresh:=(unary TVar Zero). Local Abbreviation sh:=ArithmeticSupportedLiftResult.shifted.
Local Abbreviation wit:=ArithmeticReadbackWitness.witness.
Local Ltac field a:=first [exact a|exact (and_left _ _ _ a)|let b:=constr:(and_right _ _ _ a) in field b].
Definition models J L R T:=And (conditions J) (And (model L R (Succ L)) (And (ArithmeticNormalizedFacts.model L R (Succ L) T (Succ L))
 (And (Le L (syntax_bound J)) (Le L (normal_bound J))))).
Lemma models_ren J L R T f:rename_formula f (models J L R T)=models (rename_parameters f J)(rn f L)(rn f R)(rn f T).
Proof. unfold models;cbn [rename_formula];rewrite conditions_rename,model_rename,ArithmeticNormalizedFacts.model_rename;reflexivity. Qed.
Definition with_read G J L R T n raw x V cert (m:derives G (models J L R T)) (h:derives G (nf J n x)) (e:derives G (Eq raw x))
 (rr:derives G (ArithmeticNormalizedFacts.fact T (Succ L) ArithmeticNormalizedProgram.ReadN [n;raw;cert;V])):derives G (Eq x V).
Proof.
 assert (read:derives G (ArithmeticNormalizedFacts.fact (normal_table J) (Succ (normal_bound J)) ArithmeticNormalizedProgram.ReadN [n;raw;cert;V])).
 { eapply (ArithmeticRelativeModelCarrier.two_model_fact G L (normal_bound J) L (syntax_bound J) R (syntax_table J) T (normal_table J)).
   all:first [field m|exact (original_model _ _ (and_left _ _ _ m))|exact (normal_model _ _ (and_left _ _ _ m))|exact rr]. }
 eapply (ArithmeticNormalReadIdentity.readback_identity G true _ _ _ _ n x cert V);[exact (normal_model _ _ (and_left _ _ _ m))|exact h|].
 eapply ArithmeticFactTransport.transport;[|exact read]. repeat first [split|exact e|apply eq_reflexivity|exact tt].
Defined.
Definition with_witness G J L R T n raw x V (m:derives G (models J L R T)) (h:derives G (nf J n x)) (e:derives G (Eq raw x))
 (r:derives G (wit L T n raw V)):derives G (Eq x V).
Proof.
 pose proof (renaming _ _ Datatypes.S m) as mm;rewrite models_ren in mm.
 pose proof (renaming _ _ Datatypes.S h) as hh;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in hh.
 pose proof (renaming _ _ Datatypes.S e) as ee.
 eapply ex_elim;[exact r|]. unfold shift_formula;cbn [rename_formula].
 eapply (with_read _ (rename_parameters Datatypes.S J)(shift_term L)(shift_term R)(shift_term T)(shift_term n)(shift_term raw)(shift_term x)(shift_term V)(Var 0));
 first [apply under;assumption|eapply and_right;apply here].
Defined.
Definition body K J L R T n E F t h U x:=And (models J L R T) (And (conditions K) (And (sh K E F)
 (And (replaced K Zero n (ext E U) t x) (And (replaced K Zero (Succ n) (ext F fresh) t h) (nf J n x))))).
Lemma body_ren K J L R T n E F t h U x f:rename_formula f (body K J L R T n E F t h U x)=body (rename_parameters f K)(rename_parameters f J)
 (rn f L)(rn f R)(rn f T)(rn f n)(rn f E)(rn f F)(rn f t)(rn f h)(rn f U)(rn f x).
Proof. unfold body;cbn [rename_formula];rewrite models_ren,conditions_rename,ArithmeticSupportedLiftResult.shifted_rename,
 !replaced_rename,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticHereditaryNormalSyntax.normal_rename;reflexivity. Qed.
Definition compare G K J L R T n E F t h U x V (d:derives G (body K J L R T n E F t h U x))
 (r:derives G (N.result L R L T n U h V)):derives G (Eq x V).
Proof.
 pose proof (renaming _ _ Datatypes.S d) as dd;rewrite body_ren in dd.
 eapply ex_elim;[exact r|]. unfold shift_formula;cbn [rename_formula].
 match goal with |-derives (?A0::?H0) _=>pose proof (and_right _ _ _ (here H0 A0)) as sq;pose proof (under H0 A0 _ dd) as state0 end.
 eapply (with_witness _ (rename_parameters Datatypes.S J) (shift_term L)(shift_term R)(shift_term T)(shift_term n)(Var 0)(shift_term x)(shift_term V));
 [field state0|field state0| |exact (and_right _ _ _ (and_right _ _ _ sq))].
 eapply (A.agreement _ (rename_parameters Datatypes.S K)(shift_term L)(shift_term R)(shift_term n)(shift_term E)(shift_term F)
 (shift_term t)(shift_term h)(shift_term U)(shift_term x)(Var 0)).
 unfold A.data;repeat first [field state0|field (and_left _ _ _ state0)|exact (and_left _ _ _ sq)|apply and_intro].
Defined.
End ArithmeticFusedIndexedNestedClassifierRead.
Print Assumptions ArithmeticFusedIndexedNestedClassifierRead.compare.
