From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool NArith.NArith Lia.
From Hw Require Import Syntax Theories EAInterpretation HFiniteMarginSemantics.
From CutTransfer Require Ground.
Import ListNotations.
Local Open Scope nat_scope.

Inductive matrix := atom (i j:nat) | neg (p:matrix) | impl (p q:matrix).
Fixpoint code p := match p with atom i j=>Eq(Var i)(Var j)
 | neg q=>Not(code q) | impl q s=>Imp(code q)(code s) end.
Fixpoint test (xs:list nat) p := match p with
 | atom i j => Nat.eqb (nth i xs 0) (nth j xs 0)
 | neg q=>negb (test xs q) | impl q s=>(negb(test xs q)||test xs s)%bool end.
Fixpoint rows n : list (list nat) := match n with
 | 0 => [[]] | S k=> flat_map (fun xs=>map (fun c=>c::xs) (seq 0 (S k))) (rows k) end.
Definition decide n p := forallb (fun xs=>test xs p) (rows n).
Lemma extend_row n xs c : In xs (rows n) -> c<=n -> In (c::xs) (rows (S n)).
Proof. intros h b;apply in_flat_map;exists xs;split;auto. apply in_map_iff;exists c;split;[reflexivity|apply in_seq;lia]. Qed.
Lemma row_size n xs : In xs (rows n) -> length xs=n /\ forall i,i<n->nth i xs 0<n.
Proof.
 revert xs;induction n as [|n ih];intros xs H.
 - cbn in H;destruct H as [<-|[]];split;[reflexivity|intros;lia].
 - apply in_flat_map in H as [ys [prev h]];apply in_map_iff in h as [k [<- member]].
   apply in_seq in member;destruct(ih _ prev)as [len bound];split;[cbn;lia|].
   intros [|i] hi;cbn;[lia|specialize(bound i ltac:(lia));lia].
Qed.
Definition scope n p := scoped n (code p) = true.
Lemma bounded_code p : bounded (code p).
Proof. induction p;cbn;constructor;assumption. Qed.
Lemma language T p : formula_wf T (code p)=true.
Proof. induction p;cbn;now rewrite ?IHp,?IHp1,?IHp2. Qed.
Lemma standard xs p : test xs p=true <-> predicate_arithmetic_denote (Ground.assignment xs) (code p).
Proof.
 induction p as [i j|p ih|p ih q iq].
 - change (Nat.eqb (nth i xs 0)(nth j xs 0)=true <-> N.of_nat(nth i xs 0)=N.of_nat(nth j xs 0)).
   rewrite Nat.eqb_eq;split;[apply f_equal|apply Nat2N.inj].
 - change (negb(test xs p)=true <-> ~predicate_arithmetic_denote (Ground.assignment xs) (code p)).
   rewrite <-ih;destruct(test xs p);cbn;intuition discriminate.
 - change ((negb(test xs p)||test xs q)%bool=true <-> (predicate_arithmetic_denote (Ground.assignment xs) (code p) -> predicate_arithmetic_denote (Ground.assignment xs) (code q))).
   rewrite <-ih,<-iq;destruct(test xs p),(test xs q);cbn;intuition discriminate.
Qed.
Lemma failed n p : decide n p=false ->
 exists xs,In xs(rows n) /\ test xs p=false.
Proof.
 unfold decide;generalize(rows n);induction l as [|x l ih];cbn;try discriminate.
 destruct(test x p)eqn:h;cbn;intros bad;[destruct(ih bad)as [y [a b]];exists y;auto|exists x;auto].
Qed.
Print Assumptions standard.
Print Assumptions row_size.
