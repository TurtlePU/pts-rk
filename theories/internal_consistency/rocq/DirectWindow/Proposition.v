(** Build annotated PTS terms for an implicational derivation with named
    propositional columns. The observer supplies their actual types. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRLogic DirectRFiniteTables.
Import Core CommonCodes Structural NegativeLogic FiniteTables ListNotations.
Inductive expr := col (i:nat) | arr (a b:expr).
Fixpoint rank a := match a with col _=>1|arr x y=>Nat.max(S(rank x))(rank y) end.
Fixpoint meaning {n} (F:nat->Term nat n) a := match a with col i=>F i|arr x y=>Arrow(meaning F x)(meaning F y) end.
Lemma formation {n} (G:Ctx nat n) F (types:forall i,Typed G (F i)(𝓤 1)) a :
 Typed G (meaning F a)(𝓤(rank a)).
Proof. induction a;cbn [meaning rank];auto using arrow_formation. Qed.
Lemma mapped {n m} (F:nat->Term nat n) (f:Fin n->Fin m) a :
 rename f (meaning F a)=meaning(fun i=>rename f(F i))a.
Proof. induction a;cbn [meaning];[reflexivity|rewrite rename_arrow,IHa1,IHa2;reflexivity]. Qed.
Lemma sub {n m} (F:nat->Term nat n) (f:Fin n->Term nat m) a :
 replace f (meaning F a)=meaning(fun i=>replace f(F i))a.
Proof. induction a;cbn [meaning];[reflexivity|rewrite replace_arrow,IHa1,IHa2;reflexivity]. Qed.
Inductive proof (D:list expr) : expr->Type :=
| index j : j<length D -> proof D (nth j D (col 0))
| intro a b : proof(a::D)b -> proof D(arr a b)
| elim a b : proof D(arr a b)->proof D a->proof D b.
Definition built {n} (G:Ctx nat n) A := {t:Term nat n|Typed G t A}.
Definition read_context {n} (G:Ctx nat n) F (D:list expr) :=
 forall j,j<length D->built G(meaning F(nth j D(col 0))).
Definition emit D a (d:proof D a) : forall n (G:Ctx nat n) F,
 (forall i,Typed G(F i)(𝓤 1))->read_context G F D->built G(meaning F a).
Proof.
 induction d;intros n G F sorts env.
 - exact(env _ l).
 - pose(T:=meaning F a). pose(F':=fun i=>shift(F i)).
   assert(types:forall i,Typed(G & T)(F' i)(𝓤 1)) by (intro i;exact(weakening RankSorts _ _ T (sorts i))).
   assert(e:read_context (G & T) F' (a::D)).
   { intros [|j] fits.
     - exists V0;change(Typed(G & T)V0(meaning (fun i=>rename fsucc(F i))a)).
       rewrite <-mapped;apply (tV (G & T) fzero).
     - destruct(env j ltac:(simpl in fits;lia))as [p ok];exists(shift p).
       cbn [nth];unfold F',shift;rewrite <-mapped;exact(weakening RankSorts _ _ T ok). }
   destruct(IHd _ _ _ types e)as [p ok];exists(lam T p).
   unfold F',shift in ok;rewrite <-mapped in ok;exact(tLam (formation G F sorts a) ok).
 - destruct(IHd1 _ _ _ sorts env)as [f fn];destruct(IHd2 _ _ _ sorts env)as [u arg].
   exists(app f u);exact(arrow_application _ _ _ _ _ fn arg).
Defined.
Definition arrows args goal := fold_right arr goal args.
Fixpoint discharge D a : proof D a -> proof [] (fold_left(fun a b=>arr b a)D a) :=
 match D as ctx return proof ctx a -> proof [] (fold_left(fun x y=>arr y x)ctx a) with
 | [] => fun p=>p | b::rest => fun p=>discharge rest (arr b a)(intro rest b a p) end.
Definition reader n q := @Arrow n (selector_type q)(𝓤 1).
Definition field {n} q (f:Term nat n) i := app f(lift_closed(point q i)).
Lemma fields {n} (G:Ctx nat n) q f (ok:Typed G f(reader n q)) i : Typed G(field q f i)(𝓤 1).
Proof. apply (arrow_application _ _ _ _ _ ok).
 pose proof(lift_closed_typed G _ _ (point_typed q i))as p;unfold lift_closed in p;now rewrite rename_selector_type in p. Qed.
Definition signature q a := Π (reader 0 q) (meaning(field q V0)a).
Definition observation q a (d:proof [] a) : built ε (signature q a).
Proof.
 pose(env:=ε & reader 0 q).
 assert(variable:Typed env V0(reader 1 q)).
 { change(Typed env V0(reader 1 q));pose proof(tV env fzero)as variable.
   change(Typed env V0(shift(reader 0 q)))in variable;unfold reader,shift in variable;rewrite rename_arrow,rename_selector_type in variable;exact variable. }
 destruct(emit _ _ d _ env _ (fields env q V0 variable) (fun j bad=>ltac:(simpl in bad;lia)))as [p ok].
 exists(lam(reader 0 q)p);apply (tLam (arrow_formation _ _ _ _ _ (selector_type_formation q ε)(tU ε 1)));exact ok.
Defined.
Print Assumptions observation.
Lemma signature_formed q a :
 Typed ε (signature q a)(𝓤(Nat.max (S(Nat.max (S(match q with 0=>0|S _=>1 end)) 0)) (rank a))).
Proof.
 unfold signature;apply tPi;[apply arrow_formation;[apply selector_type_formation|apply tU]|].
 apply formation;apply fields. pose proof(tV (ε & reader 0 q) fzero)as p.
 change(Typed (ε & reader 0 q) V0(shift(reader 0 q)))in p;unfold shift,reader in p;rewrite rename_arrow,rename_selector_type in p;exact p.
Qed.
Print Assumptions signature_formed.
