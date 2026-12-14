(** Compare the query at arbitrary R terms with the literal table-based Hw
    interpretation. Only the four physical fields and used free names agree. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From ModelChoice Require Rows.
From ModelQuery Require Physical Syntax.
From TableHierarchy Require Check Language.
From ModelTruth Require Connectives Translate.
Import ListNotations FirstOrder FunctionalSyntax.
Module C := TableHierarchy.Check.
Module HLang := TableHierarchy.Language.
Module Q := ModelQuery.Syntax.
Module P := ModelQuery.Physical.
Module L := Translate.
Module X := Connectives.

Definition reg i := 20+i.
Definition fields {n}(b v:nat->term n) :=
 v 0=b 0 /\ v 1=b 5 /\ v 2=b 6 /\ v 3=b 11.
Definition match_names {n} names (rho:list(term n))(v:nat->term n) xs :=
 forall i, In i xs -> v(reg i)=Q.at_slot rho(L.index names i).
Lemma fields_up {n} (b v:nat->term n) i : fields b v -> fields(Q.lifted b)(up v(reg i)).
Proof. intros [d [p [m h]]];repeat split;[exact(f_equal (trename fsucc) d)|exact(f_equal (trename fsucc) p)|exact(f_equal (trename fsucc) m)|exact(f_equal (trename fsucc) h)]. Qed.
Lemma names_up {n} names (rho:list(term n)) v i xs :
 match_names names rho v (remove Nat.eq_dec i xs) ->
 match_names (i::names)(Rows.stack rho)(up v(reg i)) xs.
Proof.
 intros old j inside;unfold up,set;cbn [L.index].
 destruct(j=?i)eqn:eqn.
 - apply Nat.eqb_eq in eqn;subst;now rewrite Nat.eqb_refl.
 - apply Nat.eqb_neq in eqn.
   rewrite (proj2(Nat.eqb_neq (reg j)(reg i))ltac:(unfold reg;lia)).
   rewrite (old j) by (apply in_in_remove;auto).
   change (trename fsucc(Q.at_slot rho(L.index names j))=Q.at_slot(map(trename fsucc)rho)(L.index names j)).
   apply Q.nth_map;reflexivity.
Qed.
Lemma bottom {n} (b:nat->term n) rho : X.exchange (Q.direct b L.bottom rho) falsity.
Proof.
 intro G;split.
 - intro h;eapply implication_elim;[exact h|apply universal_intro,implication_intro,equality_refl].
 - apply source_ex_falso.
Qed.
Local Abbreviation body v q := (fm v(C.expand q)).
Lemma every_at {n} (v:nat->term n) i q :
 body v(C.every i q)=universal(implication (less_equal(variable fzero)(trename fsucc(v 0))) (body(up v(reg i))q)).
Proof. cbn [C.expand within fm tm C.top];unfold C.obj,reg,up,set;now rewrite Nat.eqb_refl. Qed.
Lemma some_at {n} (v:nat->term n) i q :
 body v(C.some_ i q)=existential(conjunction (less_equal(variable fzero)(trename fsucc(v 0))) (body(up v(reg i))q)).
Proof. cbn [C.expand witness fm tm C.top];unfold C.obj,reg,up,set;now rewrite Nat.eqb_refl. Qed.

Theorem exchange q (ok:L.supported q) : forall n (b v:nat->term n) names rho,
 fields b v -> match_names names rho v (L.free q) ->
 X.exchange (Q.direct b (L.lower names q) rho)(body v q).
Proof.
 induction q as [c i j k|i j| |a ia d id|a ia d id|i a ia|i a ia];
 intros n b v names rho bank bind.
 - destruct bank as [dom [per [mem hier]]].
   assert (l:=bind i (or_introl eq_refl));assert (r:=bind j (or_intror(or_introl eq_refl))).
   destruct c;try contradiction.
   + change(X.exchange (ModelData.Lookup.row(b 5)(b 6)(Q.at_slot rho(L.index names i))(Q.at_slot rho(L.index names j)))
       (ModelData.Lookup.row(v 1)(v 2)(v(reg i))(v(reg j)))).
     rewrite per,mem,l,r;apply X.refl.
   + change(X.exchange (ModelData.Lookup.row(b 5)(b 11)(Q.at_slot rho(L.index names i))(Q.at_slot rho(L.index names j)))
       (ModelData.Lookup.row(v 1)(v 3)(v(reg i))(v(reg j)))).
     rewrite per,hier,l,r;apply X.refl.
 - change(X.exchange (equal (Q.at_slot rho(L.index names i))(Q.at_slot rho(L.index names j)))(equal(v(reg i))(v(reg j)))).
   rewrite (bind i (or_introl eq_refl)),(bind j (or_intror(or_introl eq_refl)));apply X.refl.
 - apply bottom.
 - destruct ok as [aa dd].
   assert (A:=ia aa n b v names rho bank (fun i h=>bind i (in_or_app _ _ _ (or_introl h)))).
   assert (D:=id dd n b v names rho bank (fun i h=>bind i (in_or_app _ _ _ (or_intror h)))).
   eapply X.chain;[apply X.no,X.arrow;[exact A|apply X.no;exact D]|apply X.both].
 - destruct ok as [aa dd]. apply X.arrow;[apply ia|apply id];auto;
   intros i h;apply bind,in_or_app;auto.
 - rewrite every_at. cbn [L.lower Q.direct]. destruct bank as [dom rest].
   rewrite dom. apply X.all,X.arrow;[apply X.refl|apply ia;[exact ok|apply fields_up;split;assumption|apply names_up,bind]].
 - rewrite some_at. cbn [L.lower L.exists_ Q.direct]. destruct bank as [dom rest].
   pose proof (ia ok _ (Q.lifted b)(up v(reg i))(i::names)(Rows.stack rho)
     (fields_up b v i (conj dom rest)) (names_up names rho v i (L.free a) bind)) as child.
   rewrite dom. eapply X.chain;[apply X.no,X.all,X.arrow;[apply X.refl|apply X.no;exact child]|apply X.some].
Qed.

Theorem formula {n} G (b v:nat->term n) names rho p fresh vars
 (bank:fields b v)(bind:match_names names rho v (L.parameters p fresh vars)) :
 derives G (FunctionalSyntax.iff (Q.direct b(L.query names p fresh vars)rho)
                     (fm v(C.expand(HLang.interpret p fresh vars)))).
Proof. apply X.internal,exchange;auto using L.source_supported. Qed.
Theorem term {n} G (b v:nat->term n) names rho t fresh vars next
 (tail:forall j x,L.supported(next j x))(bank:fields b v)
 (bind:match_names names rho v (L.free(HLang.read_term t fresh vars next))) :
 derives G (FunctionalSyntax.iff (Q.direct b(L.lower names(HLang.read_term t fresh vars next))rho)
                     (fm v(C.expand(HLang.read_term t fresh vars next)))).
Proof. apply X.internal,exchange;auto using L.term_supported. Qed.
Print Assumptions exchange.
Print Assumptions formula.
Print Assumptions term.
