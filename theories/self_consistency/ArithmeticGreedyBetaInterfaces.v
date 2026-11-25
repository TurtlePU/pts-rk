(** Align the two interfaces required by a generated beta step. The lower
    codomain typings initially refer to their own normalized domain code in
    the original binder context. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticMaximumFunctionality ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation ArithmeticNormalHistorySyntax ArithmeticGreedyProductGrades ArithmeticGreedyProductClassifier.
Module ArithmeticGreedyBetaInterfaces.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticGreedyProductGrades.ArithmeticGreedyProductGrades.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Definition recontext G P q n D E t a s g k L (eqenv:derives G (Eq D E)) (H:reading G P q n D t a s g k L):reading G P q n E t a s g k L.
Proof.
 destruct H as [m f nf form path];constructor;try assumption;apply and_intro;[|eapply and_right;exact form].
 eapply ArithmeticFactTransport.transport;[|eapply and_left;exact form];split;[apply eq_reflexivity|split;[exact eqenv|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Record interface G p n env A B y i I a b d e:Type:=Interface {
  observer:derives G (frame p);product_path:derives G (hist (p 0) (p 5) n (Pi A B) y i I);
  domain_model:ArithmeticHereditaryNormalSetup.parameters;
  domain_pass:nat->term;domain_sort:term;domain_length:term;domain_history:term;
  domain_reading:reading G domain_model domain_pass n env A a domain_sort d domain_length domain_history;
  body_model:ArithmeticHereditaryNormalSetup.parameters;
  body_pass:nat->term;body_sort:term;body_length:term;body_history:term;
  body_reading:reading G body_model body_pass (Succ n) (Ext env a) B b body_sort e body_length body_history}.
Theorem matches G p q n env A B C D y z i j I J a b c v f g d e
 (left:interface G p n env A B y i I a b f g) (right:interface G q n env C D z j J c v d e)
 (join:derives G (Eq y z)):derives G (And (Eq a c) (And (Eq b v) (And (Eq f d) (Eq g e)))).
Proof.
 destruct left as [M F P r asort al aL ar S t bsort bl bL br];destruct right as [N H Q u csort cl cL cr T w vsort vl vL vr].
 pose proof (ArithmeticGreedyProductClassifier.agree G false p q r u P Q n env A B C D y z a c asort csort f d i j al cl I J aL cL M N F H join ar cr) as first.
 pose (vr':=recontext G T w (Succ n) (Ext env c) (Ext env a) D v vsort e vl vL (binary_equal _ _ _ _ _ _ (eq_reflexivity G env) (symmetry _ _ _ (and_left _ _ _ first))) vr).
 pose proof (ArithmeticGreedyProductClassifier.agree G true p q t w S T n (Ext env a) A B C D y z b v bsort vsort g e i j bl vl I J bL vL M N F H join br vr') as second.
 apply and_intro;[eapply and_left;exact first|apply and_intro;[eapply and_left;exact second|apply and_intro;[eapply and_right;exact first|eapply and_right;exact second]]].
Qed.
Definition maxima G W R V S f g d e h k (M:derives G (model W R (Succ W))) (N:derives G (model V S (Succ V)))
 (D:derives G (Eq f d)) (E:derives G (Eq g e))
 (H:derives G (fact R (Succ W) Maximum [Succ f;g;h])) (K:derives G (fact S (Succ V) Maximum [Succ d;e;k])):derives G (Eq h k).
Proof.
 assert (K':derives G (fact S (Succ V) Maximum [Succ f;g;k])).
 { eapply ArithmeticFactTransport.transport;[|exact K];split;[apply ArithmeticEquality.successor,symmetry;exact D|split;[apply symmetry;exact E|split;[apply eq_reflexivity|exact tt]]]. }
 pose proof (ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ M H) as a;pose proof (ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ N K') as b.
 apply ArithmeticMaximumFunctionality.antisymmetric;[eapply ArithmeticMaximumFunctionality.least;[exact a|eapply and_left;exact b|eapply and_left;eapply and_right;exact b]|eapply ArithmeticMaximumFunctionality.least;[exact b|eapply and_left;exact a|eapply and_left;eapply and_right;exact a]].
Defined.
End ArithmeticGreedyBetaInterfaces.
Print Assumptions ArithmeticGreedyBetaInterfaces.matches.
Print Assumptions ArithmeticGreedyBetaInterfaces.maxima.
