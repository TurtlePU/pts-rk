(** Separate the rank and raw-digit obligations from arithmetic comparison.
    A positive digit needs its lower rank. Complete ranks need every digit
    below them. Both properties are about one numerical code at a time. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTest Require Order.
From UniformLogic Require StandardCapacity.
From GenRule Require Rule.
From HierarchyTest Require Graphs Language.
From RankCut Require Import Arithmetic Kernel Geometry.
From RankCut Require Hierarchy Objects.
From RankExt Require Import Ranks Endpoint Prefix.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation v0 := (variable fzero).
Local Abbreviation lift := (trename fsucc).
Local Abbreviation use x y := (implication_elim _ _ _ _ x y).
Local Abbreviation lhs x := (conjunction_left _ _ _ _ x).
Local Abbreviation rhs x := (conjunction_right _ _ _ _ x).
Definition located {n}(i h:term n):=existential
 (conjunction(name(lift i)v0)(Order.member v0(lift h))).
Definition active {n}(i a h:term n):=implication(Graphs.bit i a)(located i h).
Definition complete {n}(i a h:term n):=implication(equal a h)
 (implication(located i h)(Graphs.bit i a)).
Definition accounted {n}(a h c:term n):=universal
 (implication(less_equal v0(lift c))
 (conjunction(active v0(lift a)(lift h))(complete v0(lift a)(lift h)))).
Lemma loc_sub {n m}(f:Fin n->term m)i h:fsubst f(located i h)=located(tsubst f i)(tsubst f h).
Proof. unfold located;cbn [fsubst tsubst fin_match lift_sub];now rewrite name_sub,lt_sub,!Language.L.lift_tm. Qed.
Lemma act_sub {n m}(f:Fin n->term m)i a h:fsubst f(active i a h)=active(tsubst f i)(tsubst f a)(tsubst f h).
Proof. unfold active;cbn [fsubst];now rewrite Language.bit_sub,loc_sub. Qed.
Lemma full_sub {n m}(f:Fin n->term m)i a h:fsubst f(complete i a h)=complete(tsubst f i)(tsubst f a)(tsubst f h).
Proof. unfold complete;cbn [fsubst];now rewrite Language.bit_sub,loc_sub. Qed.
Lemma acc_sub {n m}(f:Fin n->term m)a h c:fsubst f(accounted a h c)=accounted(tsubst f a)(tsubst f h)(tsubst f c).
Proof. unfold accounted;cbn [fsubst tsubst lift_sub fin_match];now rewrite act_sub,full_sub,!Language.L.lift_tm. Qed.
Lemma raised {n} a h c:frename fsucc(@accounted n a h c)=accounted(lift a)(lift h)(lift c).
Proof. rewrite <-(Rule.variable_formulas _ _ fsucc (fun i=>variable(fsucc i)) (fun _=>eq_refl));
 rewrite acc_sub;repeat rewrite (Rule.variable_terms fsucc _ (fun _=>eq_refl));reflexivity. Qed.
Lemma at_index {n} G (i a h c:term n)(all:derives G(accounted a h c))(fit:derives G(less_equal i c)):
 derives G(conjunction(active i a h)(complete i a h)).
Proof. pose proof(universal_elim _ _ _ i all)as call;unfold instantiate in call;cbn [fsubst tsubst fin_match]in call;
 rewrite act_sub,full_sub,!instance_shift_term in call;exact(use call fit). Qed.
Lemma location {n} G (i r h:term n)(nm:derives G(name i r))(lo:derives G(Order.member r h)):derives G(located i h).
Proof. apply(existential_intro _ _ _ r);unfold instantiate;cbn [fsubst tsubst fin_match];
 rewrite name_sub,lt_sub,!instance_shift_term;apply conjunction_intro;assumption. Qed.
Lemma emit {n} G (i r a h:term n)(nm:derives G(name i r))(row:derives G(Graphs.member i r a h))
 (full:derives G(complete i a h)):derives G(Graphs.bit i a).
Proof. eapply disjunction_elim;[exact(rhs row)| |apply here_rule].
 exact(use(use(under _ _ _ full)(here_rule _ _))(location _ i r h (under _ _ _ nm)(under _ _ _(lhs row)))). Qed.
Definition code (right:bool):=if right then 0 else 2.
Definition grade (right:bool):=if right then 1 else 3.
Lemma project H s :seq H(rows 2 3 0 1 4 5)->seq H(arr(edge 4 5(code s)(grade s))(edge 4 5(code(negb s))(grade(negb s)))).
Proof. destruct s;[apply hright|apply hleft]. Qed.
Lemma transfer {n} G (v:nat->term n) s i (bit:derives G(Graphs.bit i(v(code s))))
 (domain:derives G(active i(v(code s))(v(grade s))))(full:derives G(complete i(v(code(negb s)))(v(grade(negb s)))))
 (same_rows:derives G(read v same)):derives G(Graphs.bit i(v(code(negb s)))).
Proof.
 eapply existential_elim;[exact(use domain bit)|].
 pose(u:=StandardCapacity.raised v).
 match goal with |-derives (?M::?J)_=>pose(P:=here_rule J M);pose(D:=M::J)end.
 assert(keep:forall A,derives G A->derives D(frename fsucc A)).
 { intros A H;apply under;exact(ModelChoice.Moves.proof _ _ H _ fsucc _ (fun B h=>in_map _ _ _ h)). }
 pose proof(keep _ same_rows)as ss.
 assert(re:forall p,frename fsucc(read v p)=read u p).
 { intros p;rewrite <-(Rule.variable_formulas _ _ fsucc (fun i=>variable(fsucc i))(fun _=>eq_refl)).
   apply natural;intro j;apply Rule.variable_terms;reflexivity. }
 rewrite re in ss. pose(agreement:=at_member _ u (lift i) v0 ss(lhs P)).
 assert(inside:derives D (Graphs.member(lift i)v0(u(code s))(u(grade s)))).
 { apply conjunction_intro;[exact(rhs P)|apply disjunction_right].
   pose proof(keep _ bit)as B;rewrite <-(Rule.variable_formulas _ _ fsucc (fun i=>variable(fsucc i))(fun _=>eq_refl)),
    Language.bit_sub in B;repeat rewrite (Rule.variable_terms fsucc _ (fun _=>eq_refl))in B;exact B. }
 pose(z:=set(set u 4(lift i))5 v0).
 pose proof(introA [] _ _(project [rows 2 3 0 1 4 5] s (mem [rows 2 3 0 1 4 5] (rows 2 3 0 1 4 5) (or_introl eq_refl))) (S n) z)as rule.
 pose(link:=use (weakening _ _ rule _ (fun B h=>False_ind _ h)) agreement).
 pose proof(keep _ full)as F.
 rewrite <-(Rule.variable_formulas _ _ fsucc (fun i=>variable(fsucc i))(fun _=>eq_refl)),full_sub in F;
 repeat rewrite (Rule.variable_terms fsucc _ (fun _=>eq_refl))in F.
 rewrite <-(Rule.variable_formulas _ _ fsucc (fun i=>variable(fsucc i))(fun _=>eq_refl)),Language.bit_sub;
 repeat rewrite (Rule.variable_terms fsucc _ (fun _=>eq_refl)).
 destruct s;exact(emit _ _ _ _ _ (lhs P)(use link inside)F).
Qed.

Lemma observations {n} G (e:nat->term n) h k
 (A:derives G(accounted(e 16)h(e 25)))(B:derives G(accounted(e 17)k(e 25)))
 (co:derives G(read(env(e 16)h(e 17)k)same)):derives G(fm e same_bits).
Proof.
 pose(v:=env(e 16)h(e 17)k);pose(u:=StandardCapacity.raised v).
 apply universal_intro,implication_intro.
 match goal with |-derives (?M::?J)_=>pose(D:=M::J);pose(fit:=here_rule J M)end.
 assert(keep:forall P,derives G P->derives D(frename fsucc P)).
 { intros P H;apply under;exact(ModelChoice.Moves.proof _ _ H _ fsucc _ (fun F f=>in_map _ _ _ f)). }
 pose proof(keep _ A)as L;pose proof(keep _ B)as R;rewrite raised in L,R.
 pose(aa:=at_index D v0 _ _ _ L fit);pose(bb:=at_index D v0 _ _ _ R fit).
 assert(both:derives D(read u same)).
 { pose proof(keep _ co)as both. change(derives D(frename fsucc(read v same)))in both.
   rewrite <-(Rule.variable_formulas _ _ fsucc (fun i=>variable(fsucc i))(fun _=>eq_refl))in both.
   erewrite natural in both;[exact both|intro j;apply Rule.variable_terms;reflexivity]. }
 change(derives D(conjunction(implication(fm(Uniform.Language.up e 0)(parity false))(fm(Uniform.Language.up e 0)(parity true)))
 (implication(fm(Uniform.Language.up e 0)(parity true))(fm(Uniform.Language.up e 0)(parity false))))).
 rewrite !parity_raw;apply conjunction_intro;apply implication_intro.
 - exact(transfer _ u false v0 (here_rule _ _) (under _ _ _ (lhs aa))(under _ _ _ (rhs bb))(under _ _ _ both)).
 - exact(transfer _ u true v0 (here_rule _ _) (under _ _ _ (lhs bb))(under _ _ _ (rhs aa))(under _ _ _ both)).
Qed.
Theorem certified {n} G (e:nat->term n) h k
 (nm:derives G(name(e 16)h))(other:derives G(name(e 17)k))
 (A:derives G(accounted(e 16)h(e 25)))(B:derives G(accounted(e 17)k(e 25)))
 (L:derives G(fm e(trace false)))(R:derives G(fm e(trace true)))
 (base:derives G(less_equal zero(e 25)))(order:derives G(fm e induction)):
 derives G(literal(e 16)h(e 17)k).
Proof.
 pose(v:=env(e 16)h(e 17)k);change(derives G(read v Ranks.law)).
 assert(fwd:derives G(read v(arr identity same)))by(exact(weakening _ _(ident_rows n v) G(fun P h=>False_ind _ h))).
 assert(back:derives G(read v(arr same identity))).
 { apply implication_intro. pose(rows:=here_rule G(read v same)).
   pose(pr:=observations _ e h k (under _ _ _ A)(under _ _ _ B) rows).
   pose(id:=recover _ e(under _ _ _ base)(under _ _ _ L)(under _ _ _ R)(under _ _ _ order)pr).
   pose(gr:=rank_agree _ v(under _ _ _ nm)(under _ _ _ other)rows).
   apply implication_intro;match goal with |-derives (?M::?J)_=>pose(no:=here_rule J M)end.
   exact(use(use no(under _ _ _ id))(under _ _ _ gr)). }
 apply implication_intro;match goal with |-derives (?M::?J)_=>pose(no:=here_rule J M)end.
 exact(use(use no(under _ _ _ fwd))(under _ _ _ back)).
Qed.
Print Assumptions certified.
