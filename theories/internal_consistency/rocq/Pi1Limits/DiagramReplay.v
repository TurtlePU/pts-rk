(** The period and payload used for a refutation need only report the
    atomic formulas queried by this particular stage and conclusion.  Both
    numbers are freely chosen arguments of the original closed classifier. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Interpretation_of_R.functional Require DirectRTheorem7.
From Hw Require Syntax.
From Robinson Require Import FiniteFold ModelDiagram.
From Uniform Require Validation.
From ModelData Require Lookup.
From ModelTruth Require Table.
From FiniteReflection Require Import Reading Inference.
From FiniteReflection Require Diagram Specialize.
From CutTransfer Require Prefix Transfer.
Import FirstOrder FunctionalSyntax ListNotations.
Module D:=Diagram.D. Module M:=Diagram.M. Module T:=Diagram.T.
Module A:=Diagram.A. Module H:=Hw.Syntax.
Unset Implicit Arguments.

Fixpoint atoms p:=match p with
 | H.All q | H.Not q=>atoms q | H.Imp a b=>atoms a++atoms b | a=>[a] end.
Fixpoint guard_atoms g:=match g with
 | leaf p=>atoms p | fork l r=>guard_atoms l++guard_atoms r | bind g=>guard_atoms g end.

Section Stage.
Variables k period payload limit:nat.
Definition represented vocab := forall a, In a vocab -> forall e,e<=limit ->
 (Validation.entry period payload(T.id a)e <-> T.den k e a).
Lemma part v w (sub:incl v w)(rep:represented w):represented v.
Proof. intros a seen;apply rep,sub,seen. Qed.

Definition row p:Diagram.family:=fun n env=>Reading.read (numeral(D.top k))(numeral period)(numeral payload)env p.
Definition assumptions g:Diagram.family:=fun n env=>Reading.test (numeral(D.top k))(numeral period)(numeral payload)env g.
Lemma row_stable p:Diagram.stable(row p).
Proof. intros m n s env;unfold row;now rewrite read_sub,!subst_numeral. Qed.
Lemma assumptions_stable g:Diagram.stable(assumptions g).
Proof. intros m n s env;unfold assumptions;now rewrite test_sub,!subst_numeral. Qed.

Lemma single a d e n G (rep:represented [a])(fit:T.room k d a<=limit)(word:e<D.size k^d):
 @reports n G (Lookup.row(numeral period)(numeral payload)(numeral(T.id a))(numeral e))(T.den k e a).
Proof.
 pose proof (T.here k d a)as room.
 pose proof(rep a (or_introl eq_refl) e ltac:(lia))as hit.
 destruct(@Lookup.at_numerals n G period payload(T.id a)e)as [yes no].
 split;[intro true;apply yes,(proj2 hit),true|intros false;apply no;tauto].
Qed.

Theorem report p:forall d e n G,represented(atoms p) -> T.room k d p<=limit ->
 e<D.size k^d -> @reports n G (row p n(numeral e))(T.den k e p).
Proof.
 induction p as [a b|r a|r a b|r a b c|p ih q jh|p ih|p ih];intros d e n G rep fit word;
  try solve[apply(single _ d);assumption].
 - cbn [T.room] in fit. apply imp_report;[apply M.sat_dec|apply(ih d)|apply(jh d)];try lia;try exact word.
   + eapply part;[apply incl_appl,incl_refl|exact rep].
   + eapply part;[apply incl_appr,incl_refl|exact rep].
 - cbn [T.room] in fit;apply imp_report;[apply M.sat_dec|apply(ih d);auto;lia|apply false_report].
 - cbn [T.room] in fit;unfold row;cbn [read];unfold raise;rewrite !rename_numeral.
   split.
   + intro every;apply(Diagram.all_yes (row p)(row_stable p)).
     intros m J i hi;apply(proj1(ih(S d)_ m J rep ltac:(lia)(Diagram.next k d e i word hi))).
     unfold T.den;apply(proj2(Diagram.Sema.hs_formula_denote_ext (M.model k) _ _ p (Diagram.valuation k e i hi))),every.
   + intro fail;destruct(ModelDiagram.counterexample k(A.get k e)p fail)as [x bad].
     assert(hi:M.val k x<=D.top k)by(apply D.top_spec,M.bound).
     apply(Diagram.all_no(row p)(row_stable p)_ _ _ _ _ hi).
     intros m J;apply(proj2(ih(S d)_ m J rep ltac:(lia)(Diagram.next k d e _ word hi))).
     unfold T.den;rewrite(Diagram.Sema.hs_formula_denote_ext(M.model k)_ _ p(Diagram.valuation k e _ hi)).
     replace(M.box k(M.val k x))with x by (apply M.ext;rewrite M.unbox by apply M.bound;reflexivity).
     exact bad.
Qed.

Theorem admission g (auth:genuine g):forall d e n G,represented(guard_atoms g) ->
 Diagram.budget k d g<=limit -> e<D.size k^d -> derives G(assumptions g n(numeral e)).
Proof.
 induction g as [a|l ih r jh|g ih];intros d e n G rep fit word.
 - apply(proj1(report _ d _ n G rep fit word)).
   destruct auth as [tag ax];exact(M.base_model k tag a ax(A.get k e)).
 - destruct auth as [left right];cbn [Diagram.budget]in fit;apply conjunction_intro;
   [apply(ih left d)|apply(jh right d)];try lia;try exact word.
   + eapply part;[apply incl_appl,incl_refl|exact rep].
   + eapply part;[apply incl_appr,incl_refl|exact rep].
 - unfold assumptions;cbn [test];unfold raise;rewrite !rename_numeral.
   apply(Diagram.all_yes(assumptions g)(assumptions_stable g)).
   intros m J i hi;apply(ih auth(S d));[exact rep|exact fit|now apply Diagram.next].
Qed.

Theorem refute b p (rep:represented(guard_atoms(Prefix.stage b)++atoms p))
 (fit:Specialize.size k(Prefix.stage b)p<=limit)(bad:~T.den k 0 p):
 @derives 0 [] (neg(Reading.close(Prefix.stage b)p)).
Proof.
 apply implication_intro;pose(G:=[Reading.close(Prefix.stage b)p]).
 pose proof(@Specialize.specialize_diagram (Prefix.stage b) p G
   (numeral(D.top k))(numeral period)(numeral payload)(here_rule [] _))as use.
 unfold Specialize.size in fit;assert(word:0<D.size k^0) by (cbn;lia).
 pose proof(admission _(Prefix.genuine b) 0 0 0 G
  (part _ _ ltac:(apply incl_appl,incl_refl)rep)ltac:(lia)word)as ok.
 pose proof(proj2(report p 0 0 0 G (part _ _ ltac:(apply incl_appr,incl_refl)rep)ltac:(lia)word)bad)as no.
 exact(implication_elim _ _ _ _ no(implication_elim _ _ _ _ use ok)).
Qed.
End Stage.
Print Assumptions report.
Print Assumptions refute.
