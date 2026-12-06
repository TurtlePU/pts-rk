(** Introduce the contradictory matrix assumption as an actual PTS binder.
    The inputs are proofs at numerals. There is no input proof at the live x. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From PTSrk.NormalizationComplexity Require Import Rank Bounds Literals SortBounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFunctionalTranslation
 DirectRFunctionalBounded DirectRFunctionalCases.
From Pi1Limits Require Import GroundDegreeShape GroundDegreeMarks GroundDegreeCases GroundDegreeWireSize
 GroundOpenCases GroundOpenRange GroundOpenCode GroundBinderPrice GroundBinderMatrix.
Import ListNotations DirectRKernel.Core Structural NegativeLogic Codes FirstOrder RankEstimate.
Unset Implicit Arguments.

Definition point {k n} (p:formula(S k)) sign (x:Term nat n) env:=
 translate_formula(signed(negb sign)p)(fin_match x env).
Definition build {k n} (p:formula(S k)) sign (x:Term nat n) g h env ge N row :=
 lam (point p sign x env) (row_term p sign (shift x)(shift g)(shift h)
    (fun j=>shift(env j))(fun j=>shift(ge j)) N V0 (fun i=>shift(row i))).
Lemma shift_instance {k n} (q:formula(S k))(x:Term nat n)env:
 shift(translate_formula q(fin_match x env))=
 translate_formula q(fin_match(shift x)(fun j=>shift(env j))).
Proof.
 unfold shift;rewrite FunctionalTranslation.formula_rename;apply FunctionalTranslation.formula_ext.
 intro j;dependent elimination j;reflexivity.
Qed.
Lemma raised {n} (G:Ctx nat n) A a T c (one:Typed G a T /\stamp a<=c):
 Typed (G & A)(shift a)(shift T) /\stamp(shift a)<=c.
Proof. split;[apply weakening,one|unfold shift;rewrite stamp_rename;apply one]. Qed.

Theorem typed {k n} (p:formula(S k)) sign (G:Ctx nat n) N x g h env ge row c limit
 (wfG:@wf nat RankSorts n G)(lit:ContextLiterals G c)(shape:ContextShape G c)
 (static:fixed(retained p)(negb sign)<=c)(rank:stamp(point p sign x env)<=c)
 (tx:Typed G x(lift_closed Domain) /\stamp x<=c)(tg:Typed G g(GoodAt x) /\stamp g<=c)
 (th:Typed G h(LeAt x(lift_closed(Codes.numeral N))) /\stamp h<=c)
 (ve:forall j,Typed G (env j)(lift_closed Domain) /\stamp(env j)<=c)
 (vg:forall j,Typed G (ge j)(GoodAt(env j)) /\stamp(ge j)<=c)
 (rows:forall i,i<=N-> Typed G (row i)(translate_formula(signed sign p)
    (fin_match(lift_closed(Codes.numeral i))env)) /\ stamp(row i)<=c /\ nodes(row i)<=limit):
 let A:=point p sign x env in let t:=build p sign x g h env ge N row in
 let size:=S(nodes A+GroundOpenRange.budget(retained p)(negb sign) N (shift x)(shift g)(shift h)
    (fun j=>shift(env j))(fun j=>shift(ge j))(1+limit+2)) in
 Typed G t (Neg A) /\ nodes t<=size /\ stamp t<=S c.
Proof.
 set(A:=point p sign x env).
 assert(formed:Typed G A(𝓤 (level(signed(negb sign)p)))).
 { apply formation;intro i;dependent elimination i as[fzero|fsucc i];[apply tx|apply ve]. }
 assert(ext:@wf nat RankSorts _ (G & A))by exact(wf_cons _ wfG formed).
 assert(extended: ContextLiterals(G & A)c /\ ContextShape(G & A)c).
 { pose proof(GroundDegreeShape.bounds A);fold A in rank;split;split;tauto || lia. }
 pose(tx':=raised G A _ _ c tx);rewrite <-lift_closed_shift in tx'.
 pose(tg':=raised G A _ _ c tg);rewrite FunctionalCases.shift_good in tg'.
 pose(th':=raised G A _ _ c th);rewrite FunctionalBounded.shift_order,<-lift_closed_shift in th'.
 assert(ve':forall j,Typed(G & A)(shift(env j))(lift_closed Domain) /\stamp(shift(env j))<=c).
 { intro j;pose proof(raised G A _ _ c (ve j))as v;now rewrite <-lift_closed_shift in v. }
 assert(vg':forall j,Typed(G & A)(shift(ge j))(GoodAt(shift(env j))) /\stamp(shift(ge j))<=c).
 { intro j;pose proof(raised G A _ _ c (vg j))as v;now rewrite FunctionalCases.shift_good in v. }
 assert(input:Typed(G & A)V0(translate_formula(signed(negb sign)p)(fin_match(shift x)(fun j=>shift(env j)))) /\ stamp (@V0 n)<=c).
 { rewrite <-shift_instance. split;[exact(tV(G & A)fzero)|cbn;lia]. }
 assert(at_num:forall i,i<=N->Typed(G & A)(shift(row i))(translate_formula(signed sign p)
    (fin_match(lift_closed(Codes.numeral i))(fun j=>shift(env j)))) /\ stamp(shift(row i))<=c /\ nodes(shift(row i))<=limit).
 { intros i sm;destruct(rows i sm)as[t [s z]]. split.
   - pose proof(weakening RankSorts _ _ A t)as after;rewrite shift_instance,<-lift_closed_shift in after;exact after.
   - unfold shift;rewrite stamp_rename,nodes_rename;auto. }
 destruct(conflicting_rows p sign (G & A) N (shift x)(shift g)(shift h) _ _ V0
   (fun i=>shift(row i)) c limit ext (proj1 extended)(proj2 extended) static tx' tg' th' ve' vg' input at_num)as[body [bill _]].
 split;[unfold build;apply(tLam formed);match type of body with Typed _ ?t _ => change(Typed (G & A) t (shift(@lift_closed n Bottom))) end;rewrite <-lift_closed_shift;exact body|].
 split;[unfold build;cbn [nodes];apply le_n_S,Nat.add_le_mono_l;exact bill|].
 unfold build;cbn [stamp];apply Nat.max_lub;[lia|apply Nat.le_trans with(m:=c);[|lia]].
 apply root;auto;try apply tx';try apply tg';try apply th'.
 - intro j;apply ve'.
 - intro j;apply vg'.
 - intros i sm;constructor;[cbn;lia|constructor;[apply(at_num i sm)|constructor]].
Qed.
Print Assumptions typed.
