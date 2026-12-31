From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget CompactMachine CompactRecords RAMInput.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest RadixOrdinaryForest.
From PTSrk.ExplicitPTS.research Require RadixArgumentLayout RadixArgumentRead.
Import ListNotations.
Set Implicit Arguments.
(** Each binary branch and each erased application consumes one internal
    compact record. Charging the two forests together keeps the native address
    width even when a file contains a long chain of unary cited uses. *)
Fixpoint internal x:=match x with RAMInput.leaf _=>0|RAMInput.unary _ a=>S(internal a)
 |RAMInput.binary _ a b=>S(internal a+internal b)|RAMInput.ternary _ a b c=>S(internal a+internal b+internal c)
 |RAMInput.quaternary _ a b c d=>S(internal a+internal b+internal c+internal d)end.
Lemma accounts x:count x=internal(logical x)+leaf_count x.
Proof. induction x;unfold count in *;cbn [logical internal leaf_count nodes]in *;lia. Qed.
Lemma code c:forall p a,L.tokens(L.main c p)+L.total(L.side c p a)<=2*internal(proof_node c)+1+L.total a.
Proof. induction c;intros p a0;cbn [L.main L.side L.tokens L.term ClosedTarget.size];try destruct name;
 cbn[L.main L.side L.tokens L.term ClosedTarget.size L.head L.atom_tree proof_node internal]in *;try lia.
 all:repeat match goal with IH:forall p a,L.tokens(L.main ?c p)+L.total(L.side ?c p a)<=_ |-context[L.side ?c ?j ?a]=>specialize(IH j a)end.
 all:unfold L.total,L.tokens in *;cbn[fold_right]in *;lia. Qed.
Lemma file f:forall p a,L.total(L.roots f p a)<=2*internal(library_node f)+L.total a.
Proof. induction f;intros p a;[cbn[L.roots library_node internal];apply Nat.le_refl|].
 cbn [L.roots];pose proof(code proof(S p+L.lib_size f)(L.roots f(S p)a))as C;specialize(IHf(S p)a);
 unfold L.total,L.tokens in *;cbn[fold_right library_node internal]in *;lia. Qed.
Definition roots lib x:=L.roots lib 0 [project x 0].
Theorem capacity lib x:logical x=library_node lib->S(L.total(roots lib x))<=2*count x.
Proof. intro Shape;unfold roots;pose proof(file lib 0 [project x 0])as F0;pose proof(size x 0)as S0;
 cbn [L.total fold_right]in F0;rewrite <-Shape in F0;rewrite accounts;lia. Qed.
Lemma mass x:forall i,RadixArgumentRead.mass(project x i)=count x+L.tokens(project x i).
Proof. induction x;intro i;cbn [project RadixArgumentRead.mass];unfold count,L.tokens in *;cbn [L.term ClosedTarget.size logical nodes]in *;
 repeat match goal with IH:forall k,RadixArgumentRead.mass(project ?t k)=_ |-context[RadixArgumentRead.mass(project ?t ?k)]=>specialize(IH k) end;
 try destruct(atom_of s(NetAdd.number v));cbn[L.atom_tree ClosedTarget.size];lia. Qed.
Lemma total_work lib x:logical x=library_node lib->RadixArgumentRead.volume(roots lib x)<=6*count x.
Proof. intro Eq;pose proof(RadixArgumentWidths.file_volume lib 0 [project x 0])as F0;
 cbn [RadixArgumentRead.volume fold_right]in F0;rewrite mass in F0;pose proof(size x 0);pose proof(leaves x);
 pose proof(f_equal CompactRecords.nodes Eq)as N;change(count x=L.lib_size lib)in N;unfold roots;lia. Qed.
Print Assumptions capacity.
