(** Prefixes are kept in reverse order while binders are entered.
    At the physical predicate, register 0 reads the prefix length and
    registers 1 onward read the certificate fields in their declared order. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
Import ListNotations FirstOrder FunctionalSyntax.

Record query := {
 run : forall n, term n -> list (term n) -> formula n;
 run_sub : forall n m (s:Fin n->term m) b xs,
   fsubst s (run n b xs)=run m (tsubst s b) (map (tsubst s) xs);
 run_ren : forall n m (r:Fin n->Fin m) b xs,
   frename r (run n b xs)=run m (trename r b) (map (trename r) xs)
}.
Arguments run _ {n} _ _.
Local Abbreviation lift := (trename fsucc).
Definition stack {n} (xs:list(term n)) := variable fzero :: map lift xs.
Lemma stack_sub {n m} (s:Fin n->term m) xs :
 map (tsubst(lift_sub s)) (stack xs)=stack(map(tsubst s)xs).
Proof. unfold stack;cbn [map];rewrite !map_map;f_equal;apply map_ext;apply lift_tm. Qed.
Lemma stack_ren {n m} (r:Fin n->Fin m) xs :
 map (trename(weak r)) (stack xs)=stack(map(trename r)xs).
Proof. unfold stack;cbn [map];rewrite !map_map;f_equal;apply map_ext;apply Cut.lift_rename. Qed.
Lemma unpack {n} (x:term n) xs :
 map (tsubst(fin_match x variable)) (stack xs)=x::xs.
Proof.
 unfold stack;cbn [map];rewrite map_map;f_equal.
 induction xs;cbn;[reflexivity|now rewrite instance_shift_term,IHxs].
Qed.
Definition slot {n} (xs:list(term n)) (i:nat) := nth i (rev xs) zero.
Lemma slot_map {n m} (f:term n->term m) (z:f zero=zero) xs i :
 f (slot xs i)=slot(map f xs)i.
Proof. unfold slot;rewrite <-map_rev;generalize (rev xs);intros ys;revert i;
 induction ys;intros [|i];cbn;auto. Qed.
Definition physical (P:stmt) : query.
Proof.
 refine {|run:=fun n b xs=>fm(slot xs)P|}.
 - intros;apply fm_sub;intro;apply slot_map;reflexivity.
 - intros;apply Cut.template_ren;intro;apply slot_map;reflexivity.
Defined.
Definition some (A:query) : query.
Proof.
 refine {|run:=fun n b xs=>existential(conjunction(less_equal(variable fzero)(lift b))
   (run A (lift b)(stack xs)))|}.
 - intros;cbn [fsubst tsubst];now rewrite run_sub,lift_tm,stack_sub.
 - intros;cbn [frename trename];now rewrite run_ren,Cut.lift_rename,stack_ren.
Defined.
Fixpoint completion (P:stmt) (k:nat) := match k with
 | 0=>physical P | S j=>some (completion P j) end.
Definition next {n} (A:query)(b:term n) xs := run A (lift b)(stack xs).
Lemma next_at {n} (A:query)(b x:term n) xs :
 instantiate (next A b xs) x=run A b (x::xs).
Proof. unfold instantiate,next;rewrite run_sub,instance_shift_term,unpack;reflexivity. Qed.
Lemma put_some {n} G (A:query)(b x:term n) xs
 (fit:derives G(less_equal x b))(yes:derives G(run A b(x::xs))) :
 derives G(run(some A)b xs).
Proof.
 apply(existential_intro _ _ _ x);unfold instantiate;cbn [fsubst tsubst fin_match];
 rewrite run_sub,!instance_shift_term,unpack;now apply conjunction_intro.
Qed.
Theorem candidate {n} G P (b:term n) past (fields:list(term n))
 (fits:forall t,In t fields -> derives G(less_equal t b))
 (yes:derives G(run(physical P)b(rev fields++past))) :
 derives G(run(completion P(length fields))b past).
Proof.
 revert past yes;induction fields as [|x xs ih];intros;[exact yes|].
 apply (put_some _ _ _ x);[apply fits;now left|].
 apply ih;[intros;apply fits;now right|].
 cbn [rev] in yes;rewrite <-app_assoc in yes;exact yes.
Qed.
Print Assumptions candidate.
