(** Costed original syntactic equality. Arithmetic literal comparison is a
    word operation in the repository cost model; de Bruijn comparison follows
    the linked unary index. This is not a bit-machine complexity claim. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes.

Module StructuralEqualityCosts.
Import NativeProofCodes.NativeProofCodes.

Fixpoint fin_costed {n m} (i : Fin n) (j : Fin m) : bool*nat :=
  match i,j with
  | fzero,fzero=>(true,1)
  | fsucc i,fsucc j=>let '(b,c):=fin_costed i j in (b,S c)
  | _,_=>(false,1) end.

Theorem fin_costed_correct n (i : Fin n) : forall m (j : Fin m),fst (fin_costed i j)=fin_eqb i j.
Proof.
  induction i; intros m j; destruct j; try reflexivity; cbn [fin_costed fin_eqb].
  pose proof (IHi _ j) as H; destruct (fin_costed i j); exact H.
Qed.

Theorem fin_costed_bound n (i : Fin n) : forall m (j : Fin m),snd (fin_costed i j)<=indexSize i.
Proof.
  induction i; intros m j; destruct j; cbn [fin_costed indexSize snd]; try lia.
  pose proof (IHi _ j) as H; destruct (fin_costed i j); cbn [snd] in H|-*; lia.
Qed.

Fixpoint term_costed {n m} (t : Term nat n) (u : Term nat m) : bool*nat :=
  match t,u with
  | 𝓤 i,𝓤 j=>(Nat.eqb i j,1)
  | var i,var j=>let '(b,c):=fin_costed i j in (b,S c)
  | Π A B,Π C D |lam A B,lam C D|app A B,app C D=>
      let '(a,c):=term_costed A C in let '(b,d):=term_costed B D in (a&&b,S (c+d))
  | _,_=>(false,1) end.

Theorem term_costed_correct n (t : Term nat n) :
  forall m (u : Term nat m),fst (term_costed t u)=term_eqb t u.
Proof.
  induction t; intros m u; destruct u; try reflexivity; cbn [term_costed term_eqb].
  - pose proof (IHt1 _ u1) as HA; pose proof (IHt2 _ u2) as HB.
    destruct (term_costed t1 u1),(term_costed t2 u2); cbn [fst] in HA,HB|-*; now rewrite HA,HB.
  - pose proof (fin_costed_correct _ f _ f0) as H; destruct (fin_costed f f0); exact H.
  - pose proof (IHt1 _ u1) as HA; pose proof (IHt2 _ u2) as HB.
    destruct (term_costed t1 u1),(term_costed t2 u2); cbn [fst] in HA,HB|-*; now rewrite HA,HB.
  - pose proof (IHt1 _ u1) as HA; pose proof (IHt2 _ u2) as HB.
    destruct (term_costed t1 u1),(term_costed t2 u2); cbn [fst] in HA,HB|-*; now rewrite HA,HB.
Qed.

Theorem term_costed_bound n (t : Term nat n) :
  forall m (u : Term nat m),snd (term_costed t u)<=encodingSize t.
Proof.
  induction t; intros m u; destruct u; cbn [term_costed encodingSize snd]; try lia.
  - pose proof (IHt1 _ u1) as HA; pose proof (IHt2 _ u2) as HB.
    destruct (term_costed t1 u1),(term_costed t2 u2); cbn [snd] in HA,HB|-*; lia.
  - pose proof (fin_costed_bound _ f _ f0) as H; destruct (fin_costed f f0); cbn [snd] in H|-*; lia.
  - pose proof (IHt1 _ u1) as HA; pose proof (IHt2 _ u2) as HB.
    destruct (term_costed t1 u1),(term_costed t2 u2); cbn [snd] in HA,HB|-*; lia.
  - pose proof (IHt1 _ u1) as HA; pose proof (IHt2 _ u2) as HB.
    destruct (term_costed t1 u1),(term_costed t2 u2); cbn [snd] in HA,HB|-*; lia.
Qed.

End StructuralEqualityCosts.
Print Assumptions StructuralEqualityCosts.fin_costed_correct.
Print Assumptions StructuralEqualityCosts.fin_costed_bound.
Print Assumptions StructuralEqualityCosts.term_costed_correct.
Print Assumptions StructuralEqualityCosts.term_costed_bound.
