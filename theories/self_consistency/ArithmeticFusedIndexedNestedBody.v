(** Recover the lift of the stored lambda and compare the captured return to the actual parent's named output. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticSupportedLiftResult
 ArithmeticFusedFlatLift ArithmeticFusedSpineBinder ArithmeticFusedIndexedNestedPhysical ArithmeticFusedIndexedNestedFusion
 ArithmeticFusedCapturedMemory ArithmeticFusedCapturedSlotOriginReturn.
Module ArithmeticFusedIndexedNestedBody.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation rn:=rename_term.
Local Abbreviation lam:=(binary TLam). Local Abbreviation ext:=(binary GExtend). Local Abbreviation app:=(binary TApp).
Local Ltac field a:=first [exact a|exact (and_left _ _ _ a)|let b:=constr:(and_right _ _ _ a) in field b].
Definition sources K J n C E t ann D h U X V x y:=And (conditions K) (And (conditions J)
 (And (replaced K Zero n E (lam ann t) (lam D h)) (And (replaced K Zero n (ext E U) t x)
 (And (typing J n C (lam D h) X) (And (typing J n C U V)
 (ArithmeticHereditaryFacts.fact (worker_table K) (Succ (worker_bound K)) ArithmeticHereditaryProgram.SubstituteForm [Zero;Zero;n;h;U;y])))))).
Lemma sources_ren K J n C E t ann D h U X V x y f:rename_formula f (sources K J n C E t ann D h U X V x y)=
 sources (rename_parameters f K) (rename_parameters f J) (rn f n)(rn f C)(rn f E)(rn f t)(rn f ann)(rn f D)(rn f h)(rn f U)(rn f X)(rn f V)(rn f x)(rn f y).
Proof. unfold sources;cbn [rename_formula];rewrite !conditions_rename,!replaced_rename,!typing_rename,ArithmeticHereditaryFacts.fact_rename,
 !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition from_sources G K J n C E t ann D h U X V x y (s:derives G (sources K J n C E t ann D h U X V x y)):derives G (Eq y x).
Proof.
 assert (head:derives G (replaced K Zero n E (lam ann t) (lam D h))) by (field s).
 pose proof (ArithmeticFusedFlatLift.binder G K Zero n E ann t (lam D h) (ltac:(field s)) head) as lift.
 pose proof (renaming _ _ Datatypes.S s) as ss;rewrite sources_ren in ss.
 eapply ex_elim;[exact lift|]. unfold shift_formula;cbn [rename_formula].
 match goal with |-derives (?D0::?G0) _=>pose proof (and_right _ _ _ (here G0 D0)) as sh;pose proof (under G0 D0 _ ss) as data end.
 pose (f:=Datatypes.S).
 pose proof (ArithmeticFusedSpineBinder.children _ (rename_parameters f K) true Zero (rn f n)(rn f E)(Var 0)
 (rn f ann)(rn f t)(rn f D)(rn f h) (ltac:(field data)) sh (ltac:(field data))) as children.
 eapply (ArithmeticFusedIndexedNestedFusion.agreement _ (rename_parameters f K)(rename_parameters f J)(rn f n)(rn f C)(rn f E)(Var 0)(rn f t)
 (rn f D)(rn f h)(rn f U)(rn f X)(rn f V)(rn f x)(rn f y)).
 unfold ArithmeticFusedIndexedNestedFusion.facts;repeat first [exact sh|field data|exact (and_right _ _ _ children)|apply and_intro].
Defined.
Definition captured G O K J P Q W m q q' tick seed g k C E n D0 F f arg ann t T D h U X V B b r x Y y
 (mk:derives G (conditions K)) (mj:derives G (conditions J))
 (orig:derives G (ArithmeticFusedCapturedMemory.origin_point O K P Q m tick n D0 (lam D h) X q k C E (lam ann t) T))
 (ret:derives G (ArithmeticFusedCapturedSlotOriginReturn.returned O K J P Q W m q' tick seed g (Succ k) (ext C ann) n D0 (ext E U) t B b r x Y))
 (function:derives G (typing J n D0 (lam D h) X)) (argument:derives G (typing J n D0 U V))
 (head:derives G (replaced K (Succ Zero) n F f (lam D h))) (op:derives G (replaced K (Succ Zero) n F arg U))
 (parent:derives G (replaced K (Succ Zero) n F (app f arg) y)):derives G (Eq y x).
Proof.
 eapply (from_sources G K J n D0 E t ann D h U X V x y).
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ ret)))) as rows.
 unfold sources;apply and_intro;[exact mk|apply and_intro;[exact mj|apply and_intro;[field orig|apply and_intro;[field rows|]]]].
 apply and_intro;[exact function|apply and_intro;[exact argument|exact (ArithmeticFusedIndexedNestedPhysical.contracted _ _ _ _ _ _ _ _ _ _ mk head op parent)]].
Defined.
End ArithmeticFusedIndexedNestedBody.
Print Assumptions ArithmeticFusedIndexedNestedBody.captured.
