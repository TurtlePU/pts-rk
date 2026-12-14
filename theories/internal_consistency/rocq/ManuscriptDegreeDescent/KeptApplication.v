(** The nonfiring branch of finish_descends for arbitrary processed
    operands. The pass count is the literal root flag from Children. *)
From Stdlib Require Import List Lia.
From ManuscriptDegreeDescent Require Export Rehead.
From ManuscriptArithmeticPass Require DegreeProgram PassRows LinkFunction Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticCallArguments ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation ap:= (binary TApp).
Lemma outputs G P H W R d s h u v x y (M:derives G(DegreeProgram.table P W R H))
 (L:derives G(DegreeProgram.link P H d s h u v x y Zero)):
 derives G(And(Eq(ap s u)x)(Eq(ap h v)y)).
Proof.
 eapply(PassRows.inspect _ _ _ _ _ Children _ _ M L);intros i ok op J f a mv E C I O.
 destruct(LinkFunction.kept i)eqn:stay.
 - destruct(LinkFunction.kept_character i a op stay)as [s0 [h0 flag]].
   pose proof(E 5)as S;pose proof(E 6)as T;rewrite s0 in S;rewrite h0 in T.
   cbn [rename_formula];rewrite !ArithmeticBinaryConstructors.binary_rename;apply and_intro;
   eapply transitivity;[|exact S| |exact T];apply ArithmeticBinaryConstructors.binary_equal;apply symmetry;
   first[exact(E 1)|exact(E 2)|exact(E 3)|exact(E 4)].
 - destruct i;try discriminate;destruct k;try discriminate.
   apply false_elim;exact(imp_elim _ _ _ (arithmetic J _ (successor_nonzero Zero))(E 7)).
Qed.
Theorem descend G V D P H W R k s h u v x y z q
 (caps:derives G(DegreeCaps.table V W R D))(pass:derives G(DegreeProgram.table P W R H))
 (raw:derives G(model W R(Succ W)))(head:derives G(DegreeCaps.cap V D s h(Succ k)k))
 (operand:derives G(DegreeCaps.cap V D u v q k))(stayed:derives G(DegreeProgram.link P H(Succ k)s h u v x y Zero))
 (pay:derives G(Le(invoke Tree[x;y;z;k])V)):derives G(DegreeCaps.cap V D x y z k).
Proof.
 pose(n:=after_stay _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ caps pass raw head stayed).
 pose(e:=outputs _ _ _ _ _ _ _ _ _ _ _ _ pass stayed).
 pose(a:=fun i=>nth i[z;k;s;u;h;v;q]Zero).
 assert(local:forall j,derives G(Le(a j)V)).
 { intros [|[|[|[|[|[|[|j]]]]]]];unfold a;cbn [nth];
   first[exact(Workspace.field _ _ _ _ _ 0 head)|exact(Workspace.field _ _ _ _ _ 1 head)|exact(Workspace.field _ _ _ _ _ 0 operand)|
   exact(Workspace.field _ _ _ _ _ 1 operand)|exact(Workspace.field _ _ _ _ _ 2 operand)|exact(Workspace.field _ _ _ _ _ 3 operand)|
   exact(transitive _ _ _ _ (ArithmeticCallBounds.call_field G Tree[x;y;z;k]2)pay)|destruct j;apply zero]. }
 assert(equal:derives G(Eq(invoke Tree[ap s u;ap h v;z;k])(invoke Tree[x;y;z;k]))).
 { apply ArithmeticCallArguments.call_equal;[reflexivity|intros [|[|[|[|j]]]] lim;try lia;
   first[exact(and_left _ _ _ e)|exact(and_right _ _ _ e)|apply eq_reflexivity]]. }
 eapply (ArithmeticFactTransport.transport _ _ _ _ [ap s u;ap h v;z;k]);
 [repeat split;first [apply eq_reflexivity|exact(and_left _ _ _ e)|exact(and_right _ _ _ e)|exact tt]|].
 eapply (DegreeCaps.install _ _ _ _ _ DegreeCaps.app_node a caps local);
 [exact(n,(operand,tt))|exact tt|apply eq_reflexivity|eapply left_equality;[apply symmetry;exact equal|exact pay]].
Qed.
Print Assumptions descend.
Definition sentence:=ArithmeticQuantifierBlocks.alls 15
 (let V:=Var 14 in let D:=Var 13 in let P:=Var 12 in let H:=Var 11 in let W:=Var 10 in let R:=Var 9 in
  let k:=Var 8 in let s:=Var 7 in let h:=Var 6 in let u:=Var 5 in let v:=Var 4 in
  let x:=Var 3 in let y:=Var 2 in let z:=Var 1 in let q:=Var 0 in
  Imp(DegreeCaps.table V W R D)(Imp(DegreeProgram.table P W R H)(Imp(model W R(Succ W))
  (Imp(DegreeCaps.cap V D s h(Succ k)k)(Imp(DegreeCaps.cap V D u v q k)
  (Imp(DegreeProgram.link P H(Succ k)s h u v x y Zero)
  (Imp(Le(invoke Tree[x;y;z;k])V)(DegreeCaps.cap V D x y z k)))))))).
Theorem universal:derives [] sentence.
Proof. do 15 apply all_intro;do 7 apply imp_intro;eapply descend;
 [do 6 apply under;apply here|do 5 apply under;apply here|do 4 apply under;apply here|
 do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Qed.
Print Assumptions universal.
