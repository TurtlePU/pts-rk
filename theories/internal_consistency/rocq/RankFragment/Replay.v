(** Each finite original H proof uses finitely many separation predicates.
    The list is computed on its actual lines. Replay uses that one list and
    one admissible choice through every MP and Gen. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories Hilbert.
From RankFragment Require Import Reading Choice World Calculus Endpoint.
From RankFragment Require Publication Equality Geometry Syntax.
Import FirstOrder FunctionalSyntax ListNotations.
Definition needed tag:=match tag with T.HSep _ p=>[p]|_=>[]end.
Definition inventory (cert:Hilbert.proof_data T.axiom_tag):=flat_map
 (fun l=>match Hilbert.reason l with Hilbert.Ax a=>needed a|_=>[]end)cert.
Lemma unwrap tag p:T.axiom_formula T.TH tag=Some p->T.raw_axiom T.TH tag=Some p /\ T.formula_wf T.TH p=true.
Proof. unfold T.axiom_formula;destruct(T.raw_axiom T.TH tag);[|discriminate].
 intro h;apply T.guard_some in h as[wf ->];auto. Qed.
Lemma sep_term a p:T.formula_wf T.TH(T.separation_formula a p)=true->T.term_wf T.TH a=true.
Proof. unfold T.separation_formula,H.Ex,H.Iff,H.And,T.mem;cbn [T.formula_wf T.term_wf].
 rewrite !T.formula_wf_ren,!T.term_wf_ren;repeat rewrite andb_true_iff;tauto. Qed.
Theorem axiom ps tag p(included:incl(needed tag)ps)(ok:T.axiom_formula T.TH tag=Some p):law ps p.
Proof.
 destruct(unwrap _ _ ok)as[r wf];destruct tag;cbn [T.raw_axiom T.is_ea T.is_h T.is_hfinite T.guard] in r;
 try discriminate;inversion r;subst;clear r;try solve[apply Calculus.K|apply S_rule|apply Calculus.C|apply distribute|apply vacuous|
 apply Calculus.instantiate|apply Equality.reflexive|apply Equality.euclid|apply Equality.fn|apply Equality.membership|
 apply(Geometry.realizes true)|apply(Geometry.realizes false)].
 all:try solve[cbn in wf;repeat rewrite Bool.andb_false_r in wf;discriminate].
 - destruct r0;[apply Equality.membership|cbn in wf;repeat rewrite Bool.andb_false_r in wf;discriminate].
 - match goal with |-law _ (T.separation_formula ?a ?q)=>pose(wa:=sep_term a q wf);rewrite <-(Syntax.term_exact a wa);
   intros n G u v cl choice args;apply Choice.separate;[apply included;now left|exact cl|exact choice|exact args]end.
Qed.
Lemma line ps prev(l:Hilbert.line T.axiom_tag)(hist:Forall(law ps)prev)
 (in_menu:match Hilbert.reason l with Hilbert.Ax t=>incl(needed t)ps|_=>True end)
 (ok:Hilbert.check_line (T.axiom_formula T.TH)prev l=true):law ps(Hilbert.claim l).
Proof. destruct l as[p why];destruct why as[tag|i j|i];cbn in ok|-*.
 - destruct(T.axiom_formula T.TH tag)as[q|]eqn:eq;try discriminate;apply H.formula_eqb_eq in ok;subst;apply(axiom _ _ _ in_menu eq).
 - destruct(nth_error prev i)as[q|]eqn:L;try discriminate;destruct q;try discriminate;destruct(nth_error prev j)as[r|]eqn:R;try discriminate.
   apply andb_true_iff in ok as[A B];apply H.formula_eqb_eq in A,B;subst.
   eapply Calculus.mp;[eapply Hilbert.forall_nth_error;[exact hist|exact L]|eapply Hilbert.forall_nth_error;[exact hist|exact R]].
 - destruct(nth_error prev i)as[q|]eqn:E;try discriminate;apply H.formula_eqb_eq in ok;subst;apply World.gen;eapply Hilbert.forall_nth_error;eassumption.
Qed.
Theorem prefix ps cert:forall prev,Forall(law ps)prev->incl(inventory cert)ps->
 Hilbert.check_lines (T.axiom_formula T.TH)prev cert=true->Forall(law ps)(map Hilbert.claim cert).
Proof. induction cert as[|l tail ih];intros prev old included checked;[constructor|].
 cbn in checked;apply andb_true_iff in checked as[head rest].
 assert(one:law ps(Hilbert.claim l)).
 { apply(line ps prev l old);[|exact head];unfold inventory in included;cbn [flat_map]in included;
   destruct(Hilbert.reason l);try exact I;intros x h;apply included,in_or_app;now left. }
 constructor;[exact one|apply(ih(prev++[Hilbert.claim l]));[apply Forall_app;split;[exact old|constructor;[exact one|constructor]]|
 intros x h;apply included,in_or_app;now right|exact rest]]. Qed.
Theorem checked cert p(ok:T.check_proof T.TH cert p=true):law(inventory cert)p.
Proof. pose(pr:=prefix (inventory cert)cert [] (Forall_nil _) (fun _ h=>h)(Hilbert.check_valid _ _ _ ok)).
 eapply Hilbert.forall_nth_error;[exact pr|exact(Hilbert.check_last _ _ _ ok)]. Qed.
Print Assumptions axiom.
Print Assumptions checked.
