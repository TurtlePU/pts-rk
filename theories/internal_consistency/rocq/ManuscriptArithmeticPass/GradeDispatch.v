(** Decode the retained grades in the old raw model, construct the Maximum
    row and perform the selected comparison inside the independent EA calculus. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseInvariant ArithmeticGroundClauseConstruction ArithmeticCallSyntax
 ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticCheckerRules ArithmeticInductionSyntax ArithmeticClauseRenaming
 ArithmeticScopeViews ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors ArithmeticTypedVariable ArithmeticArgumentPruning.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows RawViews Workspace Packets Layers BetaRows LinkLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Lemma upper_max G W U F x y (pick:bool)(M:derives G(old W U))(P:fits G F W)
 (X:derives G(Le x F))(Y:derives G(Le y F))(L:derives G(if pick then Le x y else Le y x)):
 derives G(fact U (Succ W) Maximum [x;y;if pick then y else x]).
Proof.
 pose (a:=regs [x;y]).
 assert (tiny:small G a F) by (apply bounded_regs;repeat split;assumption).
 assert (room:derives G(Le (invoke Maximum [x;y;if pick then y else x]) W)).
 { eapply transitive;[|exact P]. destruct pick;
   [pose proof(pay G (invoke Maximum [Var 0;Var 1;Var 1]) a F ltac:(vm_compute;lia) tiny)as R|
    pose proof(pay G (invoke Maximum [Var 0;Var 1;Var 0]) a F ltac:(vm_compute;lia) tiny)as R];
    rewrite ArithmeticCallSyntax.invoke_subst in R;exact R. }
 destruct pick;
 [eapply (ArithmeticGroundClauseConstruction.original_instance G maximum_right 64 W U a)|
  eapply (ArithmeticGroundClauseConstruction.original_instance G maximum_left 63 W U a)];
  first [reflexivity|exact M|intros; eapply transitive;[apply tiny|eapply transitive;[apply (ArithmeticTermTowerBounds.increasing 256)|exact P]]|
         apply eq_reflexivity|apply and_intro;[exact L|apply eq_reflexivity]|exact room].
Qed.
Definition widen G J := forall A,derives G A->derives J A.
Lemma either G Z A B (E:derives G(Or A B))
 (l:forall J,widen G J->derives J A->derives J Z)
 (r:forall J,widen G J->derives J B->derives J Z) : derives G Z.
Proof. eapply or_elim;[exact E|apply l;[unfold widen;intros;apply under;assumption|apply here]|apply r;[unfold widen;intros;apply under;assumption|apply here]]. Qed.
Definition weaken_layer G J p (m:widen G J)(D:layer G p):layer J p.
Proof. destruct D;constructor;apply m;assumption. Qed.
Lemma limits_move xs G J B f (m:ArithmeticSourceModelWitnesses.extends G J f) (L:limits G B xs):
 limits J (rn f B)(map (rn f) xs).
Proof. induction xs;[exact tt|split;[exact(m _ (fst L))|apply IHxs,(snd L)]]. Qed.
Lemma facts_numbers_ren U W a b i j r f :
 rename_formula f (facts U (Succ W) [(Natural,[a;i]);(Natural,[b;j]);(Maximum,[Succ i;j;r])])=
 facts (rn f U)(Succ(rn f W)) [(Natural,[rn f a;rn f i]);(Natural,[rn f b;rn f j]);(Maximum,[Succ(rn f i);rn f j;rn f r])].
Proof. unfold facts;cbn [map fst snd ArithmeticClauseInvariant.formulas rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma tag_ren a b f : rn f (SubjectTags.grades a b)=SubjectTags.grades (rn f a)(rn f b).
Proof. unfold SubjectTags.grades;rewrite ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma fired G p n d A s a b h u v i j r (D:layer G p)
 (B:limits G (p 6) [d;A;s;a;b;h;u;v;i;j;r])
 (numbers:derives G (facts (p 3)(Succ (p 2)) [(Natural,[a;i]);(Natural,[b;j]);(Maximum,[Succ i;j;r])]))
 (C:derives G(Eq r d))
 (U0:derives G(sc (p 4)(p 5)n u))(S0:derives G(sc (p 4)(p 5)(Succ n)s))
 (V0:derives G(sc (p 4)(p 5)n v))(H0:derives G(sc (p 4)(p 5)(Succ n)h)):
 derives G(link_packet p n d (binary TLam A s) (binary TLam (SubjectTags.grades a b) h) u v).
Proof.
 assert (M:derives G(BetaRows.ready (p 4)(p 5)(p 6)(p 7))) by
  (apply and_intro;[apply previous,D|apply and_intro;[apply substitution_model,D|apply substitute_room,D]]).
 pose (beta:=BetaRows.construct G (p 4)(p 5)(p 6)(p 7)n u s v h M
   (and_intro _ _ _ U0 (and_intro _ _ _ S0 (and_intro _ _ _ V0 H0)))).
 eapply (open_beta _ _ _ _ _ _ _ _ beta);intros J f m x y X Y.
 rewrite link_packet_ren,!ArithmeticBinaryConstructors.binary_rename,tag_ren.
 eapply (charge J (move f p) (rn f n) (rn f d) (rn f A) (rn f s) (rn f a) (rn f b) (rn f h) (rn f u) (rn f v) (rn f i) (rn f j) (rn f r) x y); [exact (move_layer _ _ _ _ m D)|exact(limits_move _ _ _ _ _ m B)|
    pose proof(m _ numbers)as N;rewrite facts_numbers_ren in N;exact N|exact(m _ C)| | | | |exact X|exact Y].
 all: first [pose proof(m _ U0) as H;rewrite sc_ren in H;exact H|
   pose proof(m _ S0)as H;rewrite sc_ren in H;exact H|pose proof(m _ V0)as H;rewrite sc_ren in H;exact H|
   pose proof(m _ H0)as H;rewrite sc_ren in H;exact H].
Qed.

Lemma limits_weaken xs G J B (m:widen G J) (P:limits G B xs):limits J B xs.
Proof. induction xs;[exact tt|split;[apply m,(fst P)|apply IHxs,(snd P)]]. Qed.
Lemma grow_list G B W xs (L:derives G(Le B W))(P:limits G B xs):limits G W xs.
Proof. induction xs;[exact tt|split;[exact(transitive _ _ _ _ (fst P) L)|apply IHxs,(snd P)]]. Qed.
Lemma snoc G B xs r (P:limits G B xs)(R:derives G(Le r B)):limits G B (xs++[r]).
Proof. induction xs;[exact (R,tt)|split;[exact(fst P)|apply IHxs,(snd P)]]. Qed.

Definition three_way G r d Z (go:forall J,widen G J -> forall k,
 derives J(match k with below=>Le (Succ r) d|hit=>Eq r d|above=>Le (Succ d) r end)->derives J Z):derives G Z.
Proof.
 eapply either;[apply (ArithmeticDiscreteOrder.compare G r d)| |].
 - intros J m L;eapply either;[apply ArithmeticDiscreteOrder.discrete,L| |];
   intros K h e;[apply (go K (fun A p=>h _ (m A p)) hit e)|apply (go K (fun A p=>h _ (m A p)) below e)].
 - intros J m H;apply (go J m above H).
Qed.
Definition with_rank G p i j Z (D:layer G p)(I:derives G(Le i (p 4)))(K:derives G(Le j (p 4)))
 (go:forall J,widen G J->forall r,derives J(Le r (p 6))->
   derives J(fact (p 3)(Succ(p 2)) Maximum [Succ i;j;r])->derives J Z):derives G Z.
Proof.
 pose (X:=transitive _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ I) (successor_room D)).
 pose (Y:=transitive _ _ _ _ K (prev_sub _ _ D)).
 pose (room:=transitive _ _ _ _ (cost_room D)(service_room D)).
 eapply either;[apply (ArithmeticDiscreteOrder.compare G (Succ i) j)| |].
 - intros J m L;eapply (go J m j (m _ Y));exact (upper_max J _ _ _ (Succ i) j true
     (m _ (raw_model D)) (m _ room) (m _ X) (m _ Y) L).
 - intros J m L;eapply (go J m (Succ i) (m _ X));exact (upper_max J _ _ _ (Succ i) j false
     (m _ (raw_model D)) (m _ room) (m _ X) (m _ Y) (ArithmeticCallBounds.forget_successor _ _ _ L)).
Qed.
Lemma selected G p n d A s a b h u v i j (D:layer G p)
 (bounds:limits G (p 4) [d;A;s;a;b;h;u;v;i;j])
 (I:derives G(fact (p 5)(Succ(p 4)) Natural [a;i]))(J0:derives G(fact (p 5)(Succ(p 4)) Natural [b;j]))
 (S0:derives G(sc (p 4)(p 5)n (binary TLam A s)))
 (H0:derives G(sc (p 4)(p 5)n (binary TLam (SubjectTags.grades a b) h)))
 (U0:derives G(sc (p 4)(p 5)n u))(V0:derives G(sc (p 4)(p 5)n v)):
 derives G(link_packet p n d (binary TLam A s) (binary TLam (SubjectTags.grades a b) h) u v).
Proof.
 pose (body:=and_right _ _ _ (ArithmeticScopeViews.node_children _ ArithmeticBinaryConstructors.LamNode _ _ _ _ _ (previous D) S0)).
 pose (labels:=and_right _ _ _ (ArithmeticScopeViews.node_children _ ArithmeticBinaryConstructors.LamNode _ _ _ _ _ (previous D) H0)).
 pose (ni:=carry _ _ _ _ _ _ _ (previous D)(raw_model D)(prev_raw _ _ D) I).
 pose (nj:=carry _ _ _ _ _ _ _ (previous D)(raw_model D)(prev_raw _ _ D) J0).
 pose (small:=grow_list _ _ _ _ (prev_sub _ _ D) bounds).
 eapply (with_rank G p i j _ D (field _ _ _ _ _ 1 I)(field _ _ _ _ _ 1 J0));intros J m r R C.
 eapply (three_way J r d);intros K f k test.
 pose (act:=fun A (H:derives G A)=>f _ (m _ H)).
 pose (dk:=weaken_layer _ _ _ act D).
 pose (nums:=and_intro _ _ _ (act _ ni) (and_intro _ _ _ (act _ nj)
                                     (and_intro _ _ _ (f _ C) (eq_reflexivity K Zero)))).
 pose (lim:=snoc K (p 6) [d;A;s;a;b;h;u;v;i;j] r (limits_weaken _ _ _ _ act small) (f _ R)).
 destruct k.
 2:exact (fired _ _ _ _ _ _ _ _ _ _ _ _ _ _ dk lim nums test (act _ U0)(act _ body)(act _ V0)(act _ labels)).
 1: pose (store:=keep K p n d (binary TLam A s) (binary TLam (SubjectTags.grades a b) h) u v (compare below) (regs [d;A;s;a;b;h;u;v;i;j;r]) dk).
 2: pose (store:=keep K p n d (binary TLam A s) (binary TLam (SubjectTags.grades a b) h) u v (compare above) (regs [d;A;s;a;b;h;u;v;i;j;r]) dk).
 all:eapply store;first [reflexivity|match goal with |-valid _=>vm_compute;repeat first [left;reflexivity|right] end|
    apply bounded_regs,lim|apply eq_reflexivity|exact nums|exact test|
    exact(act _ S0)|exact(act _ H0)|exact(act _ U0)|exact(act _ V0)].
Qed.
