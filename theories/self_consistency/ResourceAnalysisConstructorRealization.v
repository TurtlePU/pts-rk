(** Standard quoted coverage of the native operational analysis graph.
    Native residual programs retain actual type/comparison operations.
    Their evaluation agrees with the reference expression; literal equality
    with its expanded expression tree is neither needed nor claimed. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceTyping
 ResourceTypingExpression ResourceTypingAnalysis BranchingCarrier
 ResourceContextOperations ResourceContextOperationRealization
 ResourceAnalysisNative ResourceAnalysisConstructors ResourceAnalysisScope
 NamedTemplates NamedBeta.
Import ListNotations.
Module ResourceAnalysisConstructorRealization.
Import CommonCodes Core Structural.
Module BC := BranchingCarrier.BranchingCarrier.
Module RT := ResourceTyping.ResourceTyping.
Module X := ResourceTypingExpression.ResourceTypingExpression.
Module A := ResourceTypingAnalysis.ResourceTypingAnalysis.
Module N := ResourceAnalysisNative.ResourceAnalysisNative.
Module O := ResourceContextOperations.ResourceContextOperations.
Module OR := ResourceContextOperationRealization.ResourceContextOperationRealization.
Module NT := NamedTemplates.NamedTemplates.
Module NB := NamedBeta.NamedBeta.
Module F := InternalComparisonFolds.InternalComparisonFolds.
Module GT := GuardedTables.GuardedTables.
Module CC := CheckerComparisons.CheckerComparisons.
Module T := ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.
Module CMP := ResourceComparisonOperations.ResourceComparisonOperations.
Module Bridge := ResourceCarrierBridge.ResourceCarrierBridge.
Module ICMP := InternalCodeComparison.InternalCodeComparison.
Module Scope := ResourceAnalysisScope.ResourceAnalysisScope.

Definition ZipTerm x y := app(app ICMP.zip(Bridge.down_at x))(Bridge.down_at y).
Definition TraceTerm x y z b := NB.apply_spine CMP.trace [x;y;z;b].

Definition GraphAt arguments selected source proof context result residual :=
 NB.apply_spine(N.graph arguments)
 [BC.quote(encode_nat selected);BC.quote source;BC.quote proof;
  BC.quote context;BC.quote result;residual].
Definition AnalysisAt selected source proof context result residual :=
 GraphAt false selected source proof (O.encode_context context) result residual.
Definition ArgumentsAt selected source expected proofs context residual :=
 GraphAt true selected source expected proofs (O.encode_context context) residual.
Definition Leaf(b:closed_term) := app F.leaf b.
Definition Both(p q:closed_term) := app(app F.both p)q.
Lemma leaf_typed b : Typed ε b GT.boolean -> Typed ε(Leaf b)F.expression.
Proof. intro H;eapply arrow_application;[exact F.leaf_typed|exact H]. Qed.
Lemma both_typed p q : Typed ε p F.expression -> Typed ε q F.expression ->
 Typed ε(Both p q)F.expression.
Proof. intros Hp Hq;eapply arrow_application;[eapply arrow_application;[exact F.both_typed|exact Hp]|exact Hq]. Qed.
Lemma leaf_evaluation b v : b =ᵝ GT.point v -> app F.evaluate(Leaf b) =ᵝ GT.point v.
Proof. intro H;etransitivity;[apply F.evaluate_leaf_beta|exact H]. Qed.
Lemma both_evaluation p q a b :
 app F.evaluate p =ᵝ GT.point a -> app F.evaluate q =ᵝ GT.point b ->
 app F.evaluate(Both p q) =ᵝ GT.point(a && b).
Proof.
 intros Hp Hq;etransitivity;[apply F.evaluate_both_beta|].
 transitivity(app(app F.conjunction(GT.point a))(GT.point b));
 [apply beta_app;[apply beta_app;[reflexivity|exact Hp]|exact Hq]|apply F.conjunction_beta].
Qed.

Definition constructor_application r xs := NB.apply_spine(N.constructor r)xs.
Lemma constructor_application_typed r xs env result :
 NB.NamedSpine ε ([(0,N.C)]++N.args(N.family false)(N.family true)r)
   (fun _=>None) xs env ->
 NT.evaluate(N.conclusion(N.family false)(N.family true)r)env=Some result ->
 Typed ε(constructor_application r xs)result.
Proof.
 intros Hsp Hr;unfold constructor_application.
 eapply NB.named_spine_application with
   (fields:=[(0,N.C)]++N.args(N.family false)(N.family true)r)
   (e:=fun _=>None)(body:=N.conclusion(N.family false)(N.family true)r)
   (F:=N.constructor_type r).
 - exact Hsp.
 - destruct r;apply NT.close_evaluate.
 - exact Hr.
 - apply ResourceAnalysisConstructors.ResourceAnalysisConstructors.constructor_typed.
Qed.

Definition AnalysisRealized selected n(M:Term nat n)d G B e :=
 exists p h,Typed ε p F.expression /\
  Typed ε h(AnalysisAt selected(encode_term M)d G B p) /\
  app F.evaluate p =ᵝ GT.point(CC.eval e).
Definition ArgumentsRealized selected n(u:Term nat n)As ds G e :=
 exists p h,Typed ε p F.expression /\
  Typed ε h(ArgumentsAt selected(encode_term u)As ds G p) /\
  app F.evaluate p =ᵝ GT.point(CC.eval e).

Lemma evaluate_closed0 c(e:NT.environment 0) : NT.evaluate(NClosed c)e=Some c.
Proof. cbn[NT.evaluate];now rewrite lift_closed_zero. Qed.
Lemma evaluate_application0 f x(e:NT.environment 0)u v :
 NT.evaluate f e=Some u -> NT.evaluate x e=Some v ->
 NT.evaluate(NApp f x)e=Some(app u v).
Proof. intros Hf Hx;cbn[NT.evaluate];now rewrite Hf,Hx. Qed.
Ltac evaluate_result :=
 cbn[N.conclusion N.is_args N.family N.result_indices N.VariableNode N.Unary
  N.Binary N.Sort N.RVar N.RAbs N.RApp N.ArrowT N.Lambda N.Apply N.RC N.Ground
  N.At N.Atom N.O.Cons N.O.Occ N.O.Nil N.O.TypeCons N.E.Leaf N.E.Both N.E.True
  T.Check BC.Node napps fold_left AnalysisAt ArgumentsAt GraphAt
  encode_term RT.rvar RT.rabs RT.rapp RT.arrow RT.rnil RT.rcons RT.ground RT.rconst
  O.encode_context O.cons_code O.nil_code BC.quote BC.PairTerm Leaf Both NB.apply_spine];
 repeat first[apply evaluate_application0|apply evaluate_closed0|reflexivity].

Ltac named_argument H :=
 eapply NB.named_spine_cons;[|exact H|];[evaluate_result|].
Ltac named_quote :=
 eapply NB.named_spine_cons;[|apply BC.quote_typed|];[evaluate_result|].

Definition variable_witness selected i A := constructor_application N.variable
 [BC.quote(encode_nat selected);BC.quote(encode_nat i);BC.quote A;
  BinaryRealization.BinaryRealization.natural_witness i;BC.generation4 A].
Lemma variable_witness_typed selected n(i:Fin n)A :
 Typed ε(variable_witness selected(fin_number i)A)
  (AnalysisAt selected(encode_term(var i))(RT.rvar A)[(fin_number i,A)]A
    (Leaf(app(T.checker true)(BC.quote A)))).
Proof.
 unfold variable_witness;eapply constructor_application_typed.
 - cbn[N.args List.app].
   repeat(eapply NB.named_spine_cons;[reflexivity|
     first[apply BC.quote_typed|apply OR.natural_witness_typed|apply BC.generation4_typed]|]);constructor.
 - evaluate_result.
Qed.
Lemma variable_realized selected n(i:Fin n)A :
 AnalysisRealized selected n(var i)(RT.rvar A)[(fin_number i,A)]A(X.type_expression A).
Proof.
 exists(Leaf(app(T.checker true)(BC.quote A))),(variable_witness selected(fin_number i)A).
 split;[apply leaf_typed;eapply arrow_application;[apply T.checker_typed|apply BC.quote_typed]|].
 split;[apply variable_witness_typed|].
 rewrite(proj1(X.types_expression_exact A));apply leaf_evaluation,T.checker_quote_beta.
Qed.

Definition lambda_witness selected (n:nat)(ann body:code)d G B p h :=
 constructor_application N.abstraction
 [BC.quote(encode_nat selected);BC.quote ann;BC.quote body;BC.quote d;
  BC.quote(O.encode_context G);BC.quote B;p;BC.quote(RT.bound G);
  BC.quote(O.encode_context(RT.outer G));BC.generation4 ann;h;
  OR.bound_witness G;OR.outer_witness G].
Lemma lambda_witness_typed selected n(ann:Term nat n)(body:Term nat(S n))d G B p h :
 Typed ε p F.expression -> Typed ε h(AnalysisAt selected(encode_term body)d G B p) ->
 Typed ε(lambda_witness selected n(encode_term ann)(encode_term body)d G B p h)
  (AnalysisAt selected(encode_term(lam ann body))(RT.rabs d)(RT.outer G)
    (RT.arrow(RT.bound G)B)p).
Proof.
 intros Hp Hh;unfold lambda_witness;eapply constructor_application_typed.
 - cbn[N.args List.app].
   named_quote.
   named_quote.
   named_quote.
   named_quote.
   named_quote.
   named_quote.
   named_argument Hp.
   named_quote.
   named_quote.
   named_argument (BC.generation4_typed (encode_term ann)).
   named_argument Hh.
   named_argument (OR.bound_witness_typed G).
   named_argument (OR.outer_witness_typed G).
   constructor.
 - evaluate_result.
Qed.

Definition application_witness selected(f u:code)df ds G As B p D q H h k :=
 constructor_application N.application
 [BC.quote(encode_nat selected);BC.quote f;BC.quote u;BC.quote df;
  BC.quote(O.encode_context G);BC.quote As;BC.quote B;p;BC.quote ds;
  BC.quote(O.encode_context D);q;BC.quote(O.encode_context H);h;k;OR.append_witness G D].
Lemma application_witness_typed selected n(f u:Term nat n)df ds G As B p D q h k :
 Typed ε p F.expression -> Typed ε q F.expression ->
 Typed ε h(AnalysisAt selected(encode_term f)df G(RT.arrow As B)p) ->
 Typed ε k(ArgumentsAt selected(encode_term u)As ds D q) ->
 Typed ε(application_witness selected(encode_term f)(encode_term u)df ds G As B p D q(G++D)h k)
  (AnalysisAt selected(encode_term(app f u))(RT.rapp df ds)(G++D)B(Both p q)).
Proof.
 intros Hp Hq Hh Hk;unfold application_witness;eapply constructor_application_typed.
 - cbn[N.args List.app].
   named_quote.
   named_quote.
   named_quote.
   named_quote.
   named_quote.
   named_quote.
   named_quote.
   named_argument Hp.
   named_quote.
   named_quote.
   named_argument Hq.
   named_quote.
   named_argument Hh.
   named_argument Hk.
   named_argument (OR.append_witness_typed G D).
   constructor.
 - evaluate_result.
Qed.

Definition nil_witness selected source := constructor_application N.nil
 [BC.quote(encode_nat selected);BC.quote source;BC.generation4 source].
Lemma nil_witness_typed selected n(u:Term nat n) :
 Typed ε(nil_witness selected(encode_term u))
 (ArgumentsAt selected(encode_term u)RT.rnil RT.rnil [](Leaf(GT.point true))).
Proof.
 unfold nil_witness;eapply constructor_application_typed.
 - cbn[N.args List.app].
   named_quote.
   named_quote.
   named_argument (BC.generation4_typed (encode_term u)).
   constructor.
 - evaluate_result.
Qed.

Definition constant_witness selected r z b h := constructor_application N.constant
 [BC.quote(encode_nat selected);BC.quote(encode_nat r);z;b;
  BinaryRealization.BinaryRealization.natural_witness r;h].
Lemma constant_witness_typed selected n r z b h :
 Typed ε z(ZipTerm(BC.quote(encode_nat r))(BC.quote(encode_nat selected))) ->
 Typed ε b GT.boolean ->
 Typed ε h(TraceTerm(BC.quote(encode_nat r))(BC.quote(encode_nat selected))z b) ->
 Typed ε(constant_witness selected r z b h)
  (AnalysisAt selected(encode_term(@𝓤 nat n r))RT.rconst []RT.ground(Leaf b)).
Proof.
 intros Hz Hb Hh;unfold constant_witness;eapply constructor_application_typed.
 - cbn[N.args List.app].
   named_quote.
   named_quote.
   named_argument Hz.
   named_argument Hb.
   named_argument (OR.natural_witness_typed r).
   named_argument Hh.
   constructor.
 - evaluate_result.
Qed.

Definition cons_witness selected source A As d ds G T p D q H z b h k t :=
 constructor_application N.cons
 [BC.quote(encode_nat selected);BC.quote source;BC.quote A;BC.quote As;
  BC.quote d;BC.quote ds;BC.quote(O.encode_context G);BC.quote T;p;
  BC.quote(O.encode_context D);q;BC.quote(O.encode_context H);z;b;h;k;t;
  OR.append_witness G D].
Lemma cons_witness_typed selected n(u:Term nat n)A As d ds G T p D q z b h k t :
 Typed ε p F.expression -> Typed ε q F.expression ->
 Typed ε z(ZipTerm(BC.quote T)(BC.quote A)) -> Typed ε b GT.boolean ->
 Typed ε h(AnalysisAt selected(encode_term u)d G T p) ->
 Typed ε k(ArgumentsAt selected(encode_term u)As ds D q) ->
 Typed ε t(TraceTerm(BC.quote T)(BC.quote A)z b) ->
 Typed ε(cons_witness selected(encode_term u)A As d ds G T p D q(G++D)z b h k t)
 (ArgumentsAt selected(encode_term u)(RT.rcons A As)(RT.rcons d ds)(G++D)
   (Both(Both p(Leaf b))q)).
Proof.
 intros Hp Hq Hz Hb Hh Hk Ht;unfold cons_witness;eapply constructor_application_typed.
 - cbn[N.args List.app].
   named_quote.
   named_quote.
   named_quote.
   named_quote.
   named_quote.
   named_quote.
   named_quote.
   named_quote.
   named_argument Hp.
   named_quote.
   named_argument Hq.
   named_quote.
   named_argument Hz.
   named_argument Hb.
   named_argument Hh.
   named_argument Hk.
   named_argument Ht.
   named_argument (OR.append_witness_typed G D).
   constructor.
 - evaluate_result.
Qed.

End ResourceAnalysisConstructorRealization.
Print Assumptions ResourceAnalysisConstructorRealization.variable_witness_typed.
Print Assumptions ResourceAnalysisConstructorRealization.lambda_witness_typed.
Print Assumptions ResourceAnalysisConstructorRealization.application_witness_typed.
Print Assumptions ResourceAnalysisConstructorRealization.nil_witness_typed.
Print Assumptions ResourceAnalysisConstructorRealization.constant_witness_typed.
Print Assumptions ResourceAnalysisConstructorRealization.cons_witness_typed.
