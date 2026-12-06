(** A small first-order language of primitive recursion on a unary counter.
    Arithmetic and the bounded quantifiers of the published formula compile
    here. Both the instruction tree and its evaluation rules are data. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax.
From DirectWitness Require Import Observation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.

Inductive tree := tip | fork (left right : tree).
Fixpoint num n := match n with 0 => tip | S k => fork tip (num k) end.
Definition left x := match x with fork l _ => l | _ => tip end.
Definition right x := match x with fork _ r => r | _ => tip end.
Fixpoint count t := match t with tip => 0 | fork _ r => S (count r) end.
Lemma count_num n : count (num n) = n.
Proof. induction n; cbn; congruence. Qed.

Inductive program := Id | Nil | Head | Tail | Both (f g : program)
 | Then (f g : program) | Loop (base next : program).
Fixpoint iterate (base : tree) (next : tree -> tree -> tree) (fuel : tree) :=
 match fuel with tip => base | fork _ rest => next rest (iterate base next rest) end.
Fixpoint run p (x : tree) := match p with
 | Id => x | Nil => tip | Head => left x | Tail => right x
 | Both f g => fork (run f x) (run g x) | Then f g => run g (run f x)
 | Loop base next =>
    iterate (run base (right x))
      (fun i a => run next (fork i (fork a (right x)))) (left x)
 end.
Definition loop times env base next := Then (Both times env) (Loop base next).
Definition prev := Then Tail Head.
Definition param := Then Tail Tail.
Definition one := Both Nil Nil.
Definition succ f := Both Nil f.
Definition pred f := Then f Tail.
Definition nonzero f := loop f Nil Nil one.
Definition inv f := loop f Nil one Nil.
Definition plus x y := loop x y Id (succ prev).
Definition minus x y := loop y x Id (pred prev).
Definition times x y := loop x y Nil (plus prev param).
Definition power x := loop x Nil one (plus prev prev).
Definition le x y := inv (minus x y).
Definition andp x y := times (nonzero x) (nonzero y).
Definition eqp x y := andp (le x y) (le y x).
Fixpoint slot i := match i with 0 => Head | S k => Then Tail (slot k) end.
Definition scanp limit body :=
 loop limit Id (Then (Both Nil Id) body)
   (andp prev (Then (Both (succ Head) param) body)).
Definition encode_bool b := if b : bool then 1 else 0.
Definition atom_prog a := match a with
 | PEq x y => eqp (slot x) (slot y) | PLe x y => le (slot x) (slot y)
 | PZero x => eqp (slot x) Nil | PSucc x y => eqp (succ (slot x)) (slot y)
 | PAdd x y z => eqp (plus (slot x) (slot y)) (slot z)
 | PMul x y z => eqp (times (slot x) (slot y)) (slot z)
 | PExp x y => eqp (power (slot x)) (slot y)
 end.
Fixpoint compile F := match F with
 | Atom a => atom_prog a | PBot => Nil
 | PAnd a b => andp (compile a) (compile b)
 | POr a b => inv (andp (inv (compile a)) (inv (compile b)))
 | PImp a b => inv (andp (compile a) (inv (compile b)))
 | PAll i a => scanp (slot i) (compile a)
 | PEx i a => inv (scanp (slot i) (inv (compile a)))
 end.
Definition loop_run bound env base next :=
 iterate (run base env) (fun i a => run next (fork i (fork a env))) (num bound).
Lemma execute times env base next x n :
 run times x = num n ->
 run (loop times env base next) x = loop_run n (run env x) base next.
Proof. intro H. cbn [loop run left right]. now rewrite H. Qed.
Lemma add_run x y input m n : run x input = num m -> run y input = num n ->
 run (plus x y) input = num (m+n).
Proof.
 intros M N. unfold plus. rewrite (execute _ _ _ _ _ _ M),N.
 clear M N. induction m; [reflexivity|]. exact (f_equal (fork tip) IHm).
Qed.
Lemma sub_run x y input m n : run x input = num m -> run y input = num n ->
 run (minus x y) input = num (m-n).
Proof.
 intros M N. unfold minus. rewrite (execute _ _ _ _ _ _ N),M.
 clear M N. induction n; [rewrite Nat.sub_0_r; reflexivity|].
 change (right (loop_run n (num m) Id (pred prev)) = num (m-S n)).
 rewrite IHn,Nat.sub_succ_r. destruct (m-n); reflexivity.
Qed.
Lemma mul_run x y input m n : run x input = num m -> run y input = num n ->
 run (times x y) input = num (m*n).
Proof.
 intros M N. unfold times. rewrite (execute _ _ _ _ _ _ M),N. clear M N.
 induction m; [reflexivity|]. cbn [Nat.mul].
 eapply eq_trans; [apply add_run with (m:=m*n) (n:=n); [exact IHm|reflexivity]|].
 now rewrite Nat.add_comm.
Qed.
Lemma exp_run x input m : run x input = num m -> run (power x) input = num (2^m).
Proof.
 intro H. unfold power. rewrite (execute _ _ _ _ _ _ H). clear H.
 induction m; [reflexivity|]. change (run (plus prev prev) (fork (num m) (fork (loop_run m tip one (plus prev prev)) tip)) = num (2 ^ S m)).
 etransitivity; [eapply add_run with (m:=2^m) (n:=2^m); exact IHm|]. f_equal; cbn; lia.
Qed.
Lemma inv_run x input n : run x input = num n ->
 run (inv x) input = num (encode_bool (Nat.eqb n 0)).
Proof. intro H; unfold inv; rewrite (execute _ _ _ _ _ _ H); destruct n; reflexivity. Qed.
Lemma nonzero_run x input n : run x input = num n ->
 run (nonzero x) input = num (encode_bool (negb (Nat.eqb n 0))).
Proof. intro H; unfold nonzero; rewrite (execute _ _ _ _ _ _ H); destruct n; reflexivity. Qed.
Lemma le_run x y input m n : run x input = num m -> run y input = num n ->
 run (le x y) input = num (encode_bool (Nat.leb m n)).
Proof.
 intros M N. unfold le. rewrite (inv_run _ _ _ (sub_run _ _ _ _ _ M N)).
 destruct (Nat.leb_spec0 m n), (Nat.eqb_spec (m-n) 0); try reflexivity; lia.
Qed.
Lemma bool_and x y input a b : run x input = num (encode_bool a) ->
 run y input = num (encode_bool b) -> run (andp x y) input = num (encode_bool (a && b)).
Proof.
 intros X Y; unfold andp.
 rewrite (mul_run _ _ _ _ _ (nonzero_run _ _ _ X) (nonzero_run _ _ _ Y)).
 destruct a,b; reflexivity.
Qed.
Lemma bool_not x input a : run x input = num (encode_bool a) ->
 run (inv x) input = num (encode_bool (negb a)).
Proof. intro H. rewrite (inv_run _ _ _ H); destruct a; reflexivity. Qed.
Lemma eq_run x y input m n : run x input = num m -> run y input = num n ->
 run (eqp x y) input = num (encode_bool (Nat.eqb m n)).
Proof.
 intros M N. unfold eqp. rewrite (bool_and _ _ _ _ _ (le_run _ _ _ _ _ M N) (le_run _ _ _ _ _ N M)).
 destruct (Nat.leb_spec0 m n), (Nat.leb_spec0 n m), (Nat.eqb_spec m n); try reflexivity; lia.
Qed.
Definition agrees x env := forall i, run (slot i) x = num (env i).
Lemma pushed x env n : agrees x env -> agrees (fork (num n) x) (extend n env).
Proof. intros H [|i]; [reflexivity|apply H]. Qed.
Lemma atoms a x v : agrees x v ->
 run (atom_prog a) x = num (encode_bool (Observation.atom_value v a)).
Proof.
 intro H; destruct a; cbn [atom_prog Observation.atom_value]; try (apply le_run; apply H).
 all: apply eq_run; try apply H; try reflexivity.
 - cbn [succ run num]; rewrite H; reflexivity.
 - apply add_run; apply H.
 - apply mul_run; apply H.
 - apply exp_run; apply H.
Qed.
Lemma scan_run limit body x n f : run limit x = num n ->
 (forall k, run body (fork (num k) x) = num (encode_bool (f k))) ->
 run (scanp limit body) x = num (encode_bool (Observation.scan f n)).
Proof.
 intros L H. unfold scanp. rewrite (execute _ _ _ _ _ _ L). clear L.
 induction n; [exact (H 0)|]. apply bool_and; [exact IHn|exact (H (S n))].
Qed.
Theorem compile_exact F : forall x v, agrees x v ->
 run (compile F) x = num (encode_bool (Observation.eval F v)).
Proof.
 induction F; intros x v H; cbn [compile Observation.eval].
 - now apply atoms.
 - reflexivity.
 - rewrite <- Bool.negb_involutive with (b:=(negb _ || _)%bool), negb_orb,negb_involutive.
   apply bool_not,bool_and; [apply IHF1|apply bool_not,IHF2]; exact H.
 - apply bool_and; auto.
 - rewrite <- Bool.negb_involutive with (b:=(_ || _)%bool), negb_orb.
   apply bool_not,bool_and; apply bool_not; auto.
 - apply scan_run; [apply H|intro; apply IHF,pushed,H].
 - apply bool_not,scan_run; [apply H|intro; apply bool_not,IHF,pushed,H].
Qed.
Definition input p w := fork (num w) (fork (num p) tip).
Lemma input_ok p w : agrees (input p w) (Observation.environment p w).
Proof. intros [|[|i]]; try reflexivity. induction i; cbn [slot run left right]; auto. Qed.
Print Assumptions compile_exact.
