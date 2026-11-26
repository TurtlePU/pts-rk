(** Concrete introduction rules for the recursively typed decoration.
    Original typing and the already constructed ranked mark supply every
    table bound. Both source child judgments refer to their assigned marks. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticTreeCodes ArithmeticPairDeductions ArithmeticSuccessorDeductions ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticDiscreteOrder
 ArithmeticRankStampNodes ArithmeticRankStampChildren ArithmeticRankStampWitness ArithmeticWorkerBodyLabelledLambda ArithmeticSelectedStampWitness ArithmeticTypedEnvironmentSyntax
 ArithmeticSelectedStampLeaves ArithmeticSelectedStampBranches ArithmeticRankedRedexProgram ArithmeticOriginalApplicationOccurrences ArithmeticApplicationGradeDecoration
 ArithmeticFusedSelectedSpineRows ArithmeticFusedSelectedSpineJoin ArithmeticFusedSelectedApplication ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable.
Module ArithmeticFusedSelectedTypedMarkRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticFusedSelectedTypedMark.ArithmeticFusedSelectedTypedMark.
Local Abbreviation fs:=(nat->term). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation model:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation app:=(binary TApp). Local Abbreviation xt:=(binary GExtend). Local Abbreviation sort:=(unary TSort).
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation original:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation label:=ArithmeticFusedSelectedApplication.label.
Local Abbreviation btag:=ArithmeticSelectedStampBranches.btag. Local Abbreviation top:=ArithmeticSelectedStampBranches.root.
Local Ltac pick H:=first[exact H|exact(and_left _ _ _ H)|let r:=constr:(and_right _ _ _ H) in pick r].
Definition typed G X n D t T i (H:derives G(ty(obs X)n D t T)):derives G(Le(nth i[n;D;t;T]Zero)(width X)).
Proof. apply ArithmeticRankStampNodes.capacity,ArithmeticRankStampNodes.width_le;exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ i H). Defined.
Definition marked G X n D t g l h (H:derives G(payload X n D t g l h)):derives G(Le l(width X)).
Proof. exact(ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 3(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ H)))). Defined.
Definition fits G X n D t T l (H:derives G(ty(obs X)n D t T))(L:derives G(Le l(width X))):derives G(Le(key n D t T l)(size X)).
Proof.
 unfold key,size,ArithmeticFusedSelectedTypedMark.key;repeat first[exact L|exact(typed _ _ _ _ _ _ 0 H)|exact(typed _ _ _ _ _ _ 1 H)|exact(typed _ _ _ _ _ _ 2 H)|
 exact(typed _ _ _ _ _ _ 3 H)|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
Qed.
Definition leaves n D t T l j:=match j with 0=>t|1=>l|2=>T|17=>n|18=>D|_=>Zero end.
Theorem leaf G X Z (var:bool) n D t T l h g (M:derives G(model X Z))(T0:derives G(ty(obs X)n D(unary(if var then TVar else TSort)t)T))
 (P:derives G(payload X n D(unary(if var then TVar else TSort)t)g l h)):derives G(row X Z n D(unary(if var then TVar else TSort)t)T l).
Proof.
 pose(L:=marked _ _ _ _ _ _ _ _ P).
 eapply(ArithmeticFusedSelectedTypedMarkTable.at_rule G X Z(Leaf var)(leaves n D t T l)M);[exact(fits _ _ _ _ _ _ _ T0 L)| |apply and_intro;[apply and_intro;[apply eq_reflexivity|exact T0]|apply eq_reflexivity]].
 intros i hi;do 19(destruct i as [|i];[first[exact L|exact(typed _ _ _ _ _ _ 0 T0)|exact(typed _ _ _ _ _ _ 1 T0)|exact(typed _ _ _ _ _ _ 3 T0)|apply zero|
  eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact(typed _ _ _ _ _ _ 2 T0)]]|]);lia.
Qed.
Definition binder_cells n D A t T z W i g l r c j b k:=nth k[A;t;T;z;W;i;g;l;r;c;j;b;Zero;Zero;Zero;Zero;Zero;n;D]Zero.
Theorem binder G X Z bit n D A t T W z i g l r h c j b (M:derives G(model X Z))
 (T0:derives G(ty(obs X)n D(binary(btag bit)A t)T))(ST:derives G(sorted(obs X)n D A z i))(CT:derives G(ty(obs X)(Succ n)(xt D A)t W))
 (L:derives G(row X Z n D A(sort z)l))(R:derives G(row X Z(Succ n)(xt D A)t W r))
 (P:derives G(payload X n D(binary(btag bit)A t)(top bit g)(bind(top bit g)i l r)h))
 (formed:derives G(if bit then calibration X n D A t T W r c j b else Eq Zero Zero)):
 derives G(row X Z n D(binary(btag bit)A t)T(bind(top bit g)i l r)).
Proof.
 pose(ann:=and_left _ _ _ ST);pose(num:=and_right _ _ _ ST).
 pose(raw:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ P)));pose(lab:=marked _ _ _ _ _ _ _ _ P).
 pose(gb:=ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 4 raw).
 assert(kids:derives G(And(Le l(width X))(Le r(width X)))).
 { pose(both:=ArithmeticPairDeductions.right_bound G(ArithmeticTreeCodes.pair_term(top bit g)i)(ArithmeticTreeCodes.pair_term l r)).
   assert(sum:derives G(Le(ArithmeticTreeCodes.pair_term l r)(width X)))by(eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact both|exact lab]).
   apply and_intro;eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|exact sum|
    apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact sum]. }
 pose(data:=binder_cells n D A t T z W i(top bit g)l r (if bit then c else Zero) (if bit then j else Zero) (if bit then b else Zero)).
 destruct bit;[eapply(ArithmeticFusedSelectedTypedMarkTable.at_rule G X Z(Binder true)data M)|eapply(ArithmeticFusedSelectedTypedMarkTable.at_rule G X Z(Binder false)data M)].
 all:try solve[exact(fits _ _ _ _ _ _ _ T0 lab)].
 all:try solve[apply and_intro;[apply and_intro;[apply eq_reflexivity|repeat first[exact formed|exact T0|exact ST|exact CT|apply and_intro]]|apply and_intro;[exact L|exact R]]].
 1:
   let sr:=constr:(and_left _ _ _ (and_right _ _ _ formed)) in
   let nu:=constr:(and_right _ _ _ sr) in
   pose proof(ArithmeticRankStampNodes.capacity _ _ _ (ArithmeticRankStampChildren.num_width _ _ _ _ 0 nu))as cRoom;
   pose proof(ArithmeticRankStampNodes.capacity _ _ _ (ArithmeticRankStampChildren.num_width _ _ _ _ 1 nu))as jRoom;
   pose proof(ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 5(and_right _ _ _ (and_right _ _ _ formed)))as bRoom.
 all:intros a hi;do 19(destruct a as [|a];[first[exact(typed _ _ _ _ _ _ 0 T0)|exact(typed _ _ _ _ _ _ 1 T0)|exact(typed _ _ _ _ _ _ 3 T0)|
 exact(typed _ _ _ _ _ _ 2 ann)|exact(typed _ _ _ _ _ _ 2 CT)|exact(typed _ _ _ _ _ _ 3 CT)|
 exact(ArithmeticRankStampNodes.capacity _ _ _ (ArithmeticRankStampChildren.num_width _ _ _ _ 0 num))|
 exact(ArithmeticRankStampNodes.capacity _ _ _ (ArithmeticRankStampChildren.num_width _ _ _ _ 1 num))|exact gb|pick kids|assumption|apply zero]|]);lia.
Qed.
Definition app_cells n D f x T o i:=match i with 17=>n|18=>D|_=>ArithmeticFusedSelectedSpineRows.cells f x T o i end.
Theorem application G X Z n D f x T o (M:derives G(model X Z))(H:derives G(original X n D f x T o))
 (L:derives G(row X Z n D f(binary TPi(o 0)(o 1))(o 10)))(R:derives G(row X Z n D x(o 0)(o 12))):
 derives G(row X Z n D(app f x)T(label o)).
Proof.
 pose(T0:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ H)));pose(P:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H)))).
 pose(fields:=ArithmeticFusedSelectedSpineRows.field_types _ _ _ _ _ _ _ _ H).
 eapply(ArithmeticFusedSelectedTypedMarkTable.at_rule G X Z Application(app_cells n D f x T o)M).
 - exact(fits _ _ _ _ _ _ _ T0(marked _ _ _ _ _ _ _ _ P)).
 - intros j hj;do 17(destruct j as [|j];[apply fields;lia|]);destruct j as [|[|j]];[exact(typed _ _ _ _ _ _ 0 T0)|exact(typed _ _ _ _ _ _ 1 T0)|lia].
 - apply and_intro;[apply and_intro;[apply eq_reflexivity|exact H]|apply and_intro;[exact L|exact R]].
Qed.
End ArithmeticFusedSelectedTypedMarkRules.
Print Assumptions ArithmeticFusedSelectedTypedMarkRules.binder.
Print Assumptions ArithmeticFusedSelectedTypedMarkRules.application.
