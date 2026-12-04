(** On a revised boundary run the very same bounded query and return the
    original certificate, including its comparison against every standard seed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From ModelChoice Require Import Rows Choice Selected.
From ModelChoice Require Virtual Readback Moves.
From ModelSelection Require Search.
From Algebraic Require Admission Selection.
From ClosedCut Require Laws.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Lemma dominate {n} G P (b x:term n) tail i ys
 (win:derives G(winner P b(x::tail))) (size:length ys=length tail)
 (all:forall j,derives G(less_equal(numeral j)b))
 (seed:derives G(fm(names(ground_env(i::ys)))P)) : derives G(less_equal(numeral i)x).
Proof.
 apply(compare G Search.greatest (completion P(length tail)) b x (numeral i) [] (lhs win));[apply all|].
 rewrite <-size,<- (length_map (@numeral n) ys).
 apply candidate.
 - intros t h;apply in_map_iff in h as [j [<- _]];apply all.
 - unfold physical,run,slot;rewrite rev_app_distr,rev_involutive.
   erewrite fm_ext;[exact seed|]. intros [|k];[reflexivity|apply ground_slot].
Qed.
Theorem from_numerals {n} G P (b:term n) i ys Z
 (st:derives G(Virtual.stop(Laws.extend(law P(S(length ys))))b))
 (seed:derives G(fm(names(ground_env(i::ys)))P))
 (use:forall m J (r:Fin n->Fin m),Moves.include G J r -> forall xs,
   Readback.report J P (length ys)(trename r b)xs -> derives J(frename r Z)) : derives G Z.
Proof.
 pose proof(Laws.standard _ (Choice.standard P(S(length ys))))as ok.
 pose proof(fun j=>Virtual.above_standard _ ok G b j st)as all.
 apply(Readback.visit P (S(length ys)) n G Search.greatest b [] Z).
 - eapply implication_elim;[exact(lhs(Virtual.local _ G b(lhs st)))|].
   exact(numeral_seed G P b(i::ys)seed (fun j _=>all j)).
 - intros m J r inc xs size win;apply(use m J r inc xs).
   refine {|Readback.arity:=size;Readback.chosen:=win;Readback.checker:=Selected.actual J _ _ _ win;
            Readback.bounds:=Selected.fits J _ _ _ _ _ win|}.
   intros j vs count data;destruct xs as [|x tail];[discriminate|]. injection size as size.
   apply(dominate J P _ x tail j vs win);[lia| |exact data].
   intro k;pose proof(Moves.proof _ _ (all k) _ _ _ inc)as M.
   cbn [frename] in M;now rewrite rename_numeral in M.
Qed.
Definition law := Laws.extend Selection.law.
Theorem standard : Virtual.standard law.
Proof. apply Laws.standard,Choice.standard. Qed.
Theorem select {n} G (b:term n) Z (st:derives G(Virtual.stop law b))
 (use:forall m J (r:Fin n->Fin m),Moves.include G J r -> forall xs,
   Admission.report J (trename r b)xs -> derives J(frename r Z)) : derives G Z.
Proof. exact(from_numerals G Admission.criterion b 0(Admission.fields 0)Z st(Admission.seed 0 n G) use). Qed.
Print Assumptions select.
