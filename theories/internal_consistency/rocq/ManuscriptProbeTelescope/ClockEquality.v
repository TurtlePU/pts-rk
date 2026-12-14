(** Change the argument fields of an arithmetic invariant using equalities
    supplied by the clause that produced the judgment. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticFusedSymbolicVectorClock ArithmeticParallelPassObservation.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Local Abbreviation value:=ArithmeticFusedSymbolicVectorClock.value.
Local Abbreviation env:=(nat->term).
Definition prefix h (x y:env) i:=if i <? h then y i else x i.
Definition hole h (x y:env) i:=if i =? h then Var 0 else shift_term (prefix h x y i).
Lemma fill k A p x y h t:inst t(value k A (fun i=>shift_term(p i))(hole h x y))=
 value k A p (fun i=>if i =? h then t else prefix h x y i).
Proof.
 unfold inst;rewrite ArithmeticFusedSymbolicVectorClock.value_sub;apply ArithmeticFusedSymbolicVectorClock.value_ext.
 - intro i;apply ArithmeticEquality.instantiate_shift_term.
 - intros i _;unfold ArithmeticParallelPassObservation.sub,hole;destruct (i =? h);
   [reflexivity|apply ArithmeticEquality.instantiate_shift_term].
Qed.
Theorem transfer G k A p x y (fields:forall j,j<k->derives G(Eq(x j)(y j))) (input:derives G(value k A p x)):
 derives G(value k A p y).
Proof.
 assert (walk:forall h,h<=k->derives G(value k A p(prefix h x y))).
 { induction h;intro bound;[exact input|].
   pose proof(eq_subst G (x h)(y h)(value k A (fun i=>shift_term(p i))(hole h x y))
    (fields h ltac:(lia)))as step;rewrite !fill in step.
   assert (endpoints:value k A p (fun i=>if i =? h then y h else prefix h x y i)=value k A p (prefix (S h) x y)).
   { apply ArithmeticFusedSymbolicVectorClock.value_ext;[reflexivity|].
       intros j _;unfold prefix;destruct(j =? h)eqn:eq;destruct(j <? S h)eqn:new;destruct(j <? h)eqn:old;
       try reflexivity;apply Nat.eqb_eq in eq||apply Nat.eqb_neq in eq;
       apply Nat.ltb_lt in new||apply Nat.ltb_ge in new;apply Nat.ltb_lt in old||apply Nat.ltb_ge in old;subst;try reflexivity;lia. }
   rewrite <-endpoints;apply step.
   eapply (eq_rect _ (derives G) (IHh ltac:(lia)) _);apply ArithmeticFusedSymbolicVectorClock.value_ext;[reflexivity|].
   intros j _;destruct(j =? h)eqn:eq;[apply Nat.eqb_eq in eq;subst;unfold prefix;rewrite Nat.ltb_irrefl|];reflexivity. }
 eapply (eq_rect _ (derives G) (walk k ltac:(lia)) _);apply ArithmeticFusedSymbolicVectorClock.value_ext;[reflexivity|].
 intros j lt;unfold prefix;now rewrite (proj2(Nat.ltb_lt j k) lt).
Qed.
Print Assumptions transfer.
