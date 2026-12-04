(** Assemble each parent at the next workspace width. The only recursive
    requests are the original strict children, at the preceding width. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticTermTowerBounds ArithmeticScopeConstructors
 ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows RawViews Workspace Packets Layers ScopedInputs LinkLeaves GradeDispatch HeadShapes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticSourceModelWitnesses.extends.
Definition result p n d s h := packet (p 0)(p 1)(p 8)(p 9)n Tree [d;s;h].
Definition prior_result p n d s h :=packet (p 0)(p 1)(p 4)(p 5)n Tree [d;s;h].
Lemma result_ren p n d s h f : rename_formula f (result p n d s h)=result (move f p)(rn f n)(rn f d)(rn f s)(rn f h).
Proof. unfold result;rewrite packet_ren;reflexivity. Qed.
Lemma prior_result_ren p n d s h f : rename_formula f (prior_result p n d s h)=prior_result (move f p)(rn f n)(rn f d)(rn f s)(rn f h).
Proof. unfold prior_result;rewrite packet_ren;reflexivity. Qed.
Lemma limit_flag G V W U H d s h u v x y c (M:derives G(table V W U H))
 (P:derives G(link V H d s h u v x y c)):derives G(Le c (Succ Zero)).
Proof.
 eapply (inspect _ _ _ _ _ _ _ _ M P);intros k ok op J f a m E C I O.
 pose proof(E 7)as output. destruct k;try discriminate;try destruct k.
 all: eapply left_equality;[exact output|first [apply zero|apply reflexive]].
Qed.
Definition base_case G p n d s h k xs (D:layer G p)(K:operation k=Tree)(ok:valid k)
 (args:project (regs xs) k=pass_args d s h s h Zero)
 (I:inner k (regs xs)=[])(O:DegreeProgram.original k (regs xs)=[])(T:condition k (regs xs)=Eq Zero Zero)
 (L:limits G (p 4) xs)(S0:derives G(sc (p 4)(p 5)n s))(H0:derives G(sc (p 4)(p 5)n h)):
 derives G(result p n d s h).
Proof.
 pose (raw:=build _ _ _ _ _ _ k (regs xs) ok (pass_model D) (big_regs _ _ _ D L)
  (transitive _ _ _ _ (cost_room D)(dest_pass _ _ D))
  ltac:(rewrite I;apply eq_reflexivity) ltac:(rewrite O;apply eq_reflexivity) ltac:(rewrite T;apply eq_reflexivity)).
 rewrite args,K in raw. exact (pack _ _ _ _ _ _ Tree [d;s;h] _ _ _ raw (retain _ _ D _ _ S0)(retain _ _ D _ _ H0)(zero _ _)).
Qed.
Lemma body_row G p n d A s tag h x y c (D:layer G p)(deg:derives G(Le d (p 4)))
 (sa:derives G(sc (p 4)(p 5)n A))(ss:derives G(sc (p 4)(p 5)(Succ n)s))
 (st:derives G(sc (p 4)(p 5)n tag))(sh:derives G(sc (p 4)(p 5)(Succ n)h))
 (P:derives G(pass (p 0)(p 1)d s h x y c))(X:derives G(sc (p 4)(p 5)(Succ n)x))
 (Y:derives G(sc (p 4)(p 5)(Succ n)y))(C:derives G(Le c (p 4))):
 derives G(result p n d (binary TLam A s)(binary TLam tag h)).
Proof.
 pose (xs:=[d;A;s;tag;h;x;y;c]).
 assert (L:limits G (p 4) xs) by (unfold xs;repeat split;
  first [assumption|exact(field _ _ _ _ _ 1 sa)|exact(field _ _ _ _ _ 1 ss)|exact(field _ _ _ _ _ 1 st)|
         exact(field _ _ _ _ _ 1 sh)|exact(field _ _ _ _ _ 1 X)|exact(field _ _ _ _ _ 1 Y)]).
 pose (R:=build _ _ _ _ _ _ body_pass (regs xs) ltac:(vm_compute;repeat first [left;reflexivity|right])
      (pass_model D)(big_regs _ _ _ D L)(transitive _ _ _ _ (cost_room D)(dest_pass _ _ D))
      (and_intro _ _ _ P (eq_reflexivity _ Zero)) (eq_reflexivity _ Zero)(eq_reflexivity _ Zero)).
 eapply pack;[exact R|exact (save_scope _ _ ArithmeticBinaryConstructors.LamNode _ _ _ D sa X)|
   exact(save_scope _ _ ArithmeticBinaryConstructors.LamNode _ _ _ D st Y)|exact(transitive _ _ _ _ C (prev_dest _ _ D))].
Qed.
Lemma parent_row G p n d f u h v x y c z w e s l k (D:layer G p)
 (deg:derives G(Le d (p 4)))(inputs:limits G (p 4)[f;u;h;v;x;y;c;z;w;e])
 (P:derives G(pass (p 0)(p 1)d f h x y c))(Q:derives G(pass (p 0)(p 1)d u v z w e))
 (K:derives G(link (p 0)(p 1)d x y z w s l k))(S0:derives G(sc (p 8)(p 9)n s))(L0:derives G(sc (p 8)(p 9)n l)):
 derives G(result p n d (binary TApp f u)(binary TApp h v)).
Proof.
 pose (flag:=limit_flag _ _ _ _ _ _ _ _ _ _ _ _ _ (pass_model D) K).
 pose (fund:=transitive _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero G (p 4)))(successor_room D)).
 pose (start:=GradeDispatch.grow_list _ _ _ _ (prev_dest _ _ D) ((deg,inputs):limits G (p 4)[d;f;u;h;v;x;y;c;z;w;e])).
 pose (xs:=[d;f;u;h;v;x;y;c;z;w;e;s;l;k]).
 assert (bounds:limits G (p 8) xs).
 { exact (GradeDispatch.snoc _ _ _ _ (GradeDispatch.snoc _ _ _ _
     (GradeDispatch.snoc _ _ _ _ start (field _ _ _ _ _ 1 S0)) (field _ _ _ _ _ 1 L0))
       (transitive _ _ _ _ flag (transitive _ _ _ _ fund (sub_dest _ _ D)))). }
 pose (R:=build _ _ _ _ _ _ children_pass (regs xs) ltac:(vm_compute;repeat first [left;reflexivity|right])
    (pass_model D)(bounded_regs _ _ _ bounds)(pass_room D)
    (and_intro _ _ _ P (and_intro _ _ _ Q (and_intro _ _ _ K (eq_reflexivity _ Zero))))
    (eq_reflexivity _ Zero)(eq_reflexivity _ Zero)).
 eapply pack;[exact R|exact S0|exact L0|].
 eapply transitive;[|exact (cost_room D)].
 pose (ls:=bounded_regs _ _ _ inputs).
 exact (pay _ (Add (Var 0)(Add (Var 1)(Var 2))) (regs [k;e;c]) (p 6) ltac:(vm_compute;lia)
    (bounded_regs _ _ _ ((transitive _ _ _ _ flag fund,(transitive _ _ _ _ (ls 9)(prev_sub _ _ D),
       (transitive _ _ _ _ (ls 6)(prev_sub _ _ D),tt))):limits G (p 6)[k;e;c]))).
Qed.
