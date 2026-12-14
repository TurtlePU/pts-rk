(** Lift a single bounded matrix under the transport parameters. The row at
    the live variable is shared by every branch, and only the numeral row
    is supplied by the recursive producer. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From PTSrk.NormalizationComplexity Require Import Rank Bounds Literals SortBounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFunctionalSyntax
 DirectRFunctionalTranslation DirectRFunctionalFormulaLogic.
From Pi1Limits Require Import GroundDegreeShape GroundDegreeMarks GroundDegreeWireSize
 GroundOpenCases GroundOpenRange GroundOpenCode GroundProofSequent.
Import ListNotations DirectRKernel.Core Structural NegativeLogic Codes FirstOrder FunctionalSyntax RankEstimate.
Unset Implicit Arguments.

Definition retained {k} (p:formula(S k)):=frename (weak(fun i:Fin k=>fsucc(fsucc i))) p.
Definition signed {k} yes (p:formula k):=if yes:bool then p else neg p.
Lemma at_x {k n} (p:formula(S k)) (x:Term nat n) env i:
 translate_formula(instantiate(retained p)(variable(fsucc fzero)))(valuation x env i)=
 translate_formula p(fin_match x env).
Proof.
 unfold instantiate;rewrite FunctionalTranslation.formula_source_subst.
 unfold retained;rewrite FunctionalTranslation.formula_source_rename.
 apply FunctionalTranslation.formula_ext;intro j;dependent elimination j;reflexivity.
Qed.
Lemma at_i {k n} (p:formula(S k)) (x:Term nat n) env i:
 translate_formula(instantiate(retained p)(variable fzero))(valuation x env i)=
 translate_formula p(fin_match(lift_closed(Codes.numeral i))env).
Proof.
 unfold instantiate;rewrite FunctionalTranslation.formula_source_subst.
 unfold retained;rewrite FunctionalTranslation.formula_source_rename.
 apply FunctionalTranslation.formula_ext;intro j;dependent elimination j;reflexivity.
Qed.
Definition row_term {k n} (p:formula(S k)) sign (x:Term nat n) g h env ge N held row :=
 GroundOpenCode.term (retained p) (negb sign) N x g h env ge (fun i=>[held;row i]).
Theorem conflicting_rows {k n} (p:formula(S k)) (sign:bool) (G:Ctx nat n) N x g h env ge held row c limit
 (wfG:@wf nat RankSorts n G)(lit:ContextLiterals G c)(shape:ContextShape G c)
 (static:fixed(retained p)(negb sign)<=c)
 (tx:Typed G x(lift_closed Domain) /\ stamp x<=c)(tg:Typed G g(GoodAt x) /\ stamp g<=c)
 (th:Typed G h(LeAt x(lift_closed(Codes.numeral N))) /\ stamp h<=c)
 (ve:forall j,Typed G (env j)(lift_closed Domain) /\ stamp(env j)<=c)
 (vg:forall j,Typed G (ge j)(GoodAt(env j)) /\ stamp(ge j)<=c)
 (opp:Typed G held(translate_formula(signed(negb sign)p)(fin_match x env)) /\ stamp held<=c)
 (rows:forall i,i<=N-> Typed G (row i)(translate_formula(signed sign p)
    (fin_match(lift_closed(Codes.numeral i))env)) /\ stamp(row i)<=c /\ nodes(row i)<=limit):
 let t:=row_term p sign x g h env ge N held row in
 let size:=GroundOpenRange.budget (retained p)(negb sign) N x g h env ge (nodes held+limit+2) in
 Typed G t(lift_closed Bottom) /\ nodes t<=size /\ exists m,
 GroundDegreeMarks.labels G t m /\ lambda_max m<=S(c+c) /\ volume m<=2*weight(S(c+c))(n+size)*size.
Proof.
 apply(GroundOpenCode.split_wires (retained p)(negb sign) N G x g h env ge
  (fun i=>[held;row i]) c (nodes held+limit+2) wfG lit shape static tx tg th ve vg).
 intros i small;destruct(rows i small)as[ty [cap len]];split.
 - destruct sign;cbn [negb signed] in opp,ty |- *;cbn [ports];constructor.
   + cbn [neg translate_formula];rewrite at_x;exact opp.
   + constructor;[rewrite at_i;auto|constructor].
   + rewrite at_x;exact opp.
   + constructor;[cbn [neg translate_formula];rewrite at_i;auto|constructor].
 - change(S(nodes held+S(nodes(row i)+0))<=nodes held+limit+2);lia.
Qed.
Print Assumptions conflicting_rows.
