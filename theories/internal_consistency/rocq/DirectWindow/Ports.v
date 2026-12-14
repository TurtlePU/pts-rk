(** The ground verifier takes a flat list of local rules; cycles and unused
    rows are allowed. Its caller need not supply a proof of the last sequent. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From DirectWindow Require Import Window Replay Ladder Sequent Rule Proposition Sheet Observer Search Ground Matrix.
Import E ListNotations.
Definition wire := (list nat * nat)%type.
Definition fallback:sequent := ([],Bot).
Definition label (names:list sequent) i := nth i names fallback.
Definition spec (names:list sequent) (w:wire) :=
 clause(map(label names)(fst w))(label names(snd w)).
Definition local {names} (w:wire) := instance(map(label names)(fst w))(label names(snd w)).
Definition ledger names ws := fold_right And unit (map(spec names)ws).
Definition writable names ws := forall w,In w ws -> inhabited (@local names w).
Lemma lawful (em:forall P:Prop,or P (~P)) names ws (fields:writable names ws):holds zero_env(ledger names ws).
Proof.
 induction ws as [|w ws ih];cbn [ledger map fold_right holds unit];[reflexivity|split].
 - destruct(fields w (or_introl eq_refl))as [law];exact(Rule.standard em _ _ law zero_env).
 - apply ih;intros x h;apply fields;right;exact h.
Qed.
Definition readback em names ws fields f p w :=
 from_standard em (ledger names ws)(lawful em names ws fields) f p w.
Definition here j (ports:list nat):wire:=(ports,j).
Fixpoint layout {q}(p:sheet q) j : list wire :=let k:=S j in
 match p with
 | zero _ _=>[here j []]
 | one _ _ _ l=>here j [k]::layout l k
 | two _ _ _ _ l r=>let t:=k+length(labels l) in here j [k;t]::layout l k++layout r t
 | three _ _ _ _ _ l m r=>let t:=k+length(labels l) in let s:=t+length(labels m) in
   here j [k;t;s]::layout l k++layout m t++layout r s end.
Definition instruction (w:wire) := entry(fst w)(snd w).
Lemma effective {q}(p:sheet q) : forall j,map instruction(layout p j)=clauses p j.
Proof. induction p;intros;cbn [layout map clauses instruction here fst snd];rewrite ?map_app,?IHp,?IHp1,?IHp2,?IHp3;reflexivity. Qed.
Definition aligns names j (xs:list sequent) := forall i q,nth_error xs i=Some q -> label names(j+i)=q.
Lemma start names j q xs : aligns names j (q::xs) -> label names j=q.
Proof. intro fits;replace j with(j+0)at 1 by lia;apply(fits 0);reflexivity. Qed.
Lemma tail names j q xs : aligns names j(q::xs) -> aligns names(S j)xs.
Proof. intros fits i val e;replace(S j+i)with(j+S i)by lia;apply(fits(S i));exact e. Qed.
Lemma left_part names j xs ys : aligns names j(xs++ys) -> aligns names j xs.
Proof. intros fits i val e;apply fits;rewrite nth_error_app1;auto;eapply nth_error_Some;congruence. Qed.
Lemma right_part names j xs ys : aligns names j(xs++ys) -> aligns names(j+length xs)ys.
Proof. intros fits i val e;replace((j+length xs)+i)with(j+(length xs+i))by lia;apply fits;rewrite nth_error_app2;[replace(length xs+i-length xs)with i by lia;exact e|lia]. Qed.
Lemma head {q}(p:sheet q) names j : aligns names j(labels p)->label names j=q.
Proof. destruct p;apply start. Qed.
Lemma joined {q}(p:sheet q) names : forall j, aligns names j(labels p) -> writable names(layout p j).
Proof.
 induction p;intros j fits w member;pose proof(head _ _ _ fits)as root;
 cbn [labels] in fits;apply tail in fits;cbn [layout] in member.
 - destruct member as [<-|[]];constructor;unfold local;cbn;rewrite root;assumption.
 - destruct member as [<-|m];[constructor;unfold local;cbn;rewrite root,(head _ _ _ fits);assumption|eapply IHp;eauto].
 - pose proof(left_part _ _ _ _ fits)as l;pose proof(right_part _ _ _ _ fits)as r.
   destruct member as [<-|m];[constructor;unfold local;cbn [here fst snd map];rewrite root,(head _ _ _ l),(head _ _ _ r);assumption|].
   apply in_app_iff in m as [m|m];[eapply IHp1|eapply IHp2];eauto.
 - pose proof(left_part _ _ _ _ fits)as l;pose proof(right_part _ _ _ _ fits)as rest.
   pose proof(left_part _ _ _ _ rest)as m;pose proof(right_part _ _ _ _ rest)as r.
   destruct member as [<-|within];[constructor;unfold local;cbn [here fst snd map];rewrite root,(head _ _ _ l),(head _ _ _ m),(head _ _ _ r);assumption|].
   apply in_app_iff in within as [used|next];[eapply IHp1;eauto|].
   apply in_app_iff in next as [used|used];[eapply IHp2|eapply IHp3];eauto.
Qed.
Definition public {q}(p:sheet q) : writable (labels p)(layout p 0).
Proof. apply joined;intros i val at_i;unfold label;exact(nth_error_nth _ _ fallback at_i). Defined.
Print Assumptions readback.
Print Assumptions public.
