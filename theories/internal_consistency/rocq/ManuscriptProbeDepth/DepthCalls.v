(** Bounded requests to the induction hypothesis at the literal child. *)
From Stdlib Require Import List Lia.
From ManuscriptProbeDepth Require Export DepthInstall.
From ManuscriptObservationCost Require Payment.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptArithmeticEquations Require EquationRows EquationProgram.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticOrderDeductions ArithmeticPairDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition selection (code signed:bool):=if code then Erasure else if signed then Signed else Step.
Definition fields (code:bool) (n d u v:term):=if code then [n;d;u] else [n;d;u;v].
Definition code_node i:=match i with Equation _=>false|_=>true end.
Definition task code signed (e:env) d n u v:=
 let op:=opcode_of(selection code signed) in
 Imp(fact(e 1)(Succ(e 0))op(fields code n d u v))
    (fact(e 5)(Succ(e 4))op(fields code(Succ n)d u v)).
Definition schema code signed:=task code signed (fun i=>Var(4+i))(Var 3)(Var 0)(Var 1)(Var 2).
Lemma matrix code b e d a:instance 3(schema code)b e d a=task code b e d(a 0)(a 1)(a 2).
Proof. unfold instance,schema,task;cbn [subst_formula];rewrite !fact_subst;destruct code,b;reflexivity. Qed.
Lemma small code b:bounded(schema code b).
Proof. apply bounded_imp;apply fact_bounded. Qed.
Definition history code:=past(both 3(schema code)).
Definition locals (code:bool) n u v j:=nth j [n;u;if code then Zero else v]Zero.
Lemma room_locals G V H code b n d u v (R:derives G(fact H(Succ V)(opcode_of(selection code b))(fields code n d u v))):
 forall j,j<3->derives G(Le(locals code n u v j)V).
Proof. intros [|[|[|j]]] lt;try lia;destruct code;first
 [exact(Payment.within _ _ _ _ _ 0 R)|exact(Payment.within _ _ _ _ _ 2 R)|
  exact(Payment.within _ _ _ _ _ 3 R)|apply zero]. Qed.
Lemma unpack G code b e d n u v (I:derives G(at_index(both 3(schema code))e d))
 (R:derives G(fact(e 1)(Succ(e 0))(opcode_of(selection code b))(fields code n d u v))):
 derives G(fact(e 5)(Succ(e 4))(opcode_of(selection code b))(fields code(Succ n)d u v)).
Proof. pose proof(BoundedWalk.read _ _ _ b _ _ _ I (room_locals _ _ _ code b _ _ _ _ R)) as F;
 rewrite matrix in F;destruct code;exact(imp_elim _ _ _ F R). Qed.
Lemma prior G code b e root n d u v (I:derives G(history code e root))(lt:derives G(Le(Succ d)root))
 (R:derives G(fact(e 1)(Succ(e 0))(opcode_of(selection code b))(fields code n d u v))):
 derives G(fact(e 5)(Succ(e 4))(opcode_of(selection code b))(fields code(Succ n)d u v)).
Proof. pose proof(ArithmeticPrefixRules.use_row _ _ _ _ I lt) as L;rewrite prop_inst in L;exact(unpack _ _ _ _ _ _ _ _ L R). Qed.
Lemma bin_left G tag x y:derives G(Le(Succ x)(binary tag x y)).
Proof. eapply transitive;[apply ArithmeticPairDeductions.left_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. Qed.
Lemma bin_right G tag x y:derives G(Le(Succ y)(binary tag x y)).
Proof. eapply transitive;[apply ArithmeticPairDeductions.right_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. Qed.
Lemma domain G a b A B:derives G(Le(Succ A)(TypingProgram.prod a b A B)).
Proof. eapply transitive;[|apply ArithmeticCallBounds.forget_successor,bin_left];apply bin_right. Qed.
Lemma children G e i a root (I:derives G(history(code_node i)e root))
 (key:derives G(Eq(nth 1(snd(output i a))Zero)root))
 (src:TypingViews.premises G(e 1)(Succ(e 0))(kids i a)):
 derives G(EquationRows.rows(e 5)(Succ(e 4))(kids i(raised a))).
Proof.
 nodes i;repeat first[apply rows_cons|solve[apply eq_reflexivity]|
 solve[first[eapply(prior _ true false e root _ _ _ Zero)|eapply(prior _ false true e root)|eapply(prior _ false false e root)];
 [exact I|eapply right_equality;[exact key|first[apply bin_left|apply bin_right|apply domain|apply ArithmeticPairDeductions.right_bound]]|
 first[exact(src 0 _ _ eq_refl)|exact(src 1 _ _ eq_refl)]]]].
Qed.
Print Assumptions children.
