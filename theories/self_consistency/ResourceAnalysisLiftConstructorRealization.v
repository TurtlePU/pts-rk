(** Standard constructor applications for the independent native lifting graph.
    Only actual source, index and context operation witnesses are supplied. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceAnalysisLiftConstructors
 ResourceSourceLiftRealization ResourceAnalysisConstructorRealization ResourceAnalysisShift.
Import ListNotations.
Module ResourceAnalysisLiftConstructorRealization.
Import CommonCodes Core Structural.
Definition GraphAt arguments selected k source target proof context context' result residual :=
 NamedBeta.NamedBeta.apply_spine(ResourceAnalysisLift.ResourceAnalysisLift.graph arguments)
 [BranchingCarrier.BranchingCarrier.quote(encode_nat selected);BranchingCarrier.BranchingCarrier.quote(encode_nat k);BranchingCarrier.BranchingCarrier.quote source;BranchingCarrier.BranchingCarrier.quote target;
  BranchingCarrier.BranchingCarrier.quote proof;BranchingCarrier.BranchingCarrier.quote context;BranchingCarrier.BranchingCarrier.quote context';BranchingCarrier.BranchingCarrier.quote result;residual].
Definition AnalysisAt selected k source target proof G G' result residual :=
 GraphAt false selected k source target proof(ResourceContextOperations.ResourceContextOperations.encode_context G)(ResourceContextOperations.ResourceContextOperations.encode_context G')result residual.
Definition ArgumentsAt selected k source target expected proofs G G' residual :=
 GraphAt true selected k source target expected proofs(ResourceContextOperations.ResourceContextOperations.encode_context G)(ResourceContextOperations.ResourceContextOperations.encode_context G')residual.
Definition constructor_application r xs := NamedBeta.NamedBeta.apply_spine(ResourceAnalysisLift.ResourceAnalysisLift.constructor r)xs.
Lemma constructor_application_typed r xs env result :
 NamedBeta.NamedBeta.NamedSpine ε ([(0,ResourceAnalysisNative.ResourceAnalysisNative.C)]++ResourceAnalysisLift.ResourceAnalysisLift.lift_args(ResourceAnalysisLift.ResourceAnalysisLift.family false)(ResourceAnalysisLift.ResourceAnalysisLift.family true)r)
   (fun _=>None) xs env ->
 NamedTemplates.NamedTemplates.evaluate(ResourceAnalysisLift.ResourceAnalysisLift.lift_conclusion(ResourceAnalysisLift.ResourceAnalysisLift.family false)(ResourceAnalysisLift.ResourceAnalysisLift.family true)r)env=Some result ->
 Typed ε(constructor_application r xs)result.
Proof.
 intros Hsp Hr;unfold constructor_application.
 eapply NamedBeta.NamedBeta.named_spine_application with
 (fields:=[(0,ResourceAnalysisNative.ResourceAnalysisNative.C)]++ResourceAnalysisLift.ResourceAnalysisLift.lift_args(ResourceAnalysisLift.ResourceAnalysisLift.family false)(ResourceAnalysisLift.ResourceAnalysisLift.family true)r)
 (e:=fun _=>None)(body:=ResourceAnalysisLift.ResourceAnalysisLift.lift_conclusion(ResourceAnalysisLift.ResourceAnalysisLift.family false)(ResourceAnalysisLift.ResourceAnalysisLift.family true)r)
 (F:=ResourceAnalysisLift.ResourceAnalysisLift.constructor_type r).
 - exact Hsp.
 - destruct r;apply NamedTemplates.NamedTemplates.close_evaluate.
 - exact Hr.
 - apply ResourceAnalysisLiftConstructors.ResourceAnalysisLiftConstructors.constructor_typed.
Qed.
Ltac evaluate_result :=
 cbn[ResourceAnalysisLift.ResourceAnalysisLift.lift_conclusion ResourceAnalysisLift.ResourceAnalysisLift.lift_result ResourceAnalysisLift.ResourceAnalysisLift.family ResourceAnalysisLift.ResourceAnalysisLift.At
 ResourceAnalysisNative.ResourceAnalysisNative.is_args ResourceAnalysisNative.ResourceAnalysisNative.VariableNode ResourceAnalysisNative.ResourceAnalysisNative.Unary ResourceAnalysisNative.ResourceAnalysisNative.Binary ResourceAnalysisNative.ResourceAnalysisNative.Sort ResourceAnalysisNative.ResourceAnalysisNative.RVar ResourceAnalysisNative.ResourceAnalysisNative.RAbs ResourceAnalysisNative.ResourceAnalysisNative.RApp
 ResourceAnalysisNative.ResourceAnalysisNative.ArrowT ResourceAnalysisNative.ResourceAnalysisNative.Lambda ResourceAnalysisNative.ResourceAnalysisNative.Apply ResourceAnalysisNative.ResourceAnalysisNative.RC ResourceAnalysisNative.ResourceAnalysisNative.Ground ResourceAnalysisNative.ResourceAnalysisNative.At ResourceAnalysisNative.ResourceAnalysisNative.Atom
 ResourceContextOperationsNative.ResourceContextOperationsNative.Cons ResourceContextOperationsNative.ResourceContextOperationsNative.Occ ResourceContextOperationsNative.ResourceContextOperationsNative.Nil ResourceContextOperationsNative.ResourceContextOperationsNative.TypeCons ResourceAnalysisNative.ResourceAnalysisNative.E.Leaf ResourceAnalysisNative.ResourceAnalysisNative.E.Both ResourceAnalysisNative.ResourceAnalysisNative.E.True
 ResourceAnalysisNative.ResourceAnalysisNative.CMP.Zip ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.Check BranchingCarrier.BranchingCarrier.Node napps fold_left AnalysisAt ArgumentsAt GraphAt
 encode_term ResourceTyping.ResourceTyping.rvar ResourceTyping.ResourceTyping.rabs ResourceTyping.ResourceTyping.rapp ResourceTyping.ResourceTyping.arrow ResourceTyping.ResourceTyping.rnil ResourceTyping.ResourceTyping.rcons ResourceTyping.ResourceTyping.ground ResourceTyping.ResourceTyping.rconst
 ResourceContextOperations.ResourceContextOperations.encode_context ResourceContextOperations.ResourceContextOperations.cons_code ResourceContextOperations.ResourceContextOperations.nil_code ResourceContextOperations.ResourceContextOperations.occurrence BranchingCarrier.BranchingCarrier.quote BranchingCarrier.BranchingCarrier.PairTerm
 ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both NamedBeta.NamedBeta.apply_spine ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code
 ResourceSourceLiftBinary.ResourceSourceLiftBinary.Num ResourceSourceLiftBinary.ResourceSourceLiftBinary.Succ ResourceSourceLiftIndex.ResourceSourceLiftIndex.Lift ResourceSourceLift.ResourceSourceLift.Lift];
 repeat first[apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.evaluate_application0|apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.evaluate_closed0|reflexivity].
Ltac named_argument H :=
 eapply NamedBeta.NamedBeta.named_spine_cons;[|exact H|];[evaluate_result|].
Ltac named_quote :=
 eapply NamedBeta.NamedBeta.named_spine_cons;[|apply BranchingCarrier.BranchingCarrier.quote_typed|];[evaluate_result|].
Lemma shift_context_app k G D : ResourceAnalysisShift.ResourceAnalysisShift.shift_context k(G++D)=ResourceAnalysisShift.ResourceAnalysisShift.shift_context k G++ResourceAnalysisShift.ResourceAnalysisShift.shift_context k D.
Proof. apply ResourceAnalysisShift.ResourceAnalysisShift.map_context_app. Qed.

Definition constant_witness selected k r z b h := constructor_application ResourceAnalysisNative.ResourceAnalysisNative.constant
 [BranchingCarrier.BranchingCarrier.quote(encode_nat selected);BranchingCarrier.BranchingCarrier.quote(encode_nat k);BranchingCarrier.BranchingCarrier.quote(encode_nat r);z;b;
  ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_witness r;h].
Lemma constant_witness_typed selected k n r z b h :
 Typed ε z(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.ZipTerm(BranchingCarrier.BranchingCarrier.quote(encode_nat r))(BranchingCarrier.BranchingCarrier.quote(encode_nat selected))) ->
 Typed ε b GuardedTables.GuardedTables.boolean ->
 Typed ε h(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.TraceTerm(BranchingCarrier.BranchingCarrier.quote(encode_nat r))(BranchingCarrier.BranchingCarrier.quote(encode_nat selected))z b) ->
 Typed ε(constant_witness selected k r z b h)
  (AnalysisAt selected k(encode_term(@𝓤 nat n r))(ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code k(@𝓤 nat n r))ResourceTyping.ResourceTyping.rconst [] [] ResourceTyping.ResourceTyping.ground(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf b)).
Proof.
 intros Hz Hb Hh;unfold constant_witness;eapply constructor_application_typed.
 - cbn[ResourceAnalysisLift.ResourceAnalysisLift.lift_args ResourceAnalysisLift.ResourceAnalysisLift.lift_args_from List.app].
   named_quote;named_quote;named_quote;named_argument Hz;named_argument Hb.
   named_argument(ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_witness_typed r);named_argument Hh;constructor.
 - evaluate_result.
Qed.
Definition variable_witness selected k i A := constructor_application ResourceAnalysisNative.ResourceAnalysisNative.variable
 [BranchingCarrier.BranchingCarrier.quote(encode_nat selected);BranchingCarrier.BranchingCarrier.quote(encode_nat k);BranchingCarrier.BranchingCarrier.quote(encode_nat i);
  BranchingCarrier.BranchingCarrier.quote(encode_nat(ResourceAnalysisShift.ResourceAnalysisShift.shift_index k i));BranchingCarrier.BranchingCarrier.quote A;ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness k i;BranchingCarrier.BranchingCarrier.generation4 A].
Lemma variable_witness_typed selected k n(i:Fin n)A :
 Typed ε(variable_witness selected k(fin_number i)A)
 (AnalysisAt selected k(encode_term(var i))(ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code k(var i))(ResourceTyping.ResourceTyping.rvar A)
 [(fin_number i,A)](ResourceAnalysisShift.ResourceAnalysisShift.shift_context k[(fin_number i,A)])A
 (ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf(app(ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker true)(BranchingCarrier.BranchingCarrier.quote A)))).
Proof.
 unfold variable_witness;eapply constructor_application_typed.
 - cbn[ResourceAnalysisLift.ResourceAnalysisLift.lift_args ResourceAnalysisLift.ResourceAnalysisLift.lift_args_from List.app].
   named_quote;named_quote;named_quote;named_quote;named_quote.
   named_argument(ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness_typed k(fin_number i));named_argument(BranchingCarrier.BranchingCarrier.generation4_typed A);constructor.
 - cbn[ResourceAnalysisShift.ResourceAnalysisShift.shift_context ResourceAnalysisShift.ResourceAnalysisShift.map_context List.map];evaluate_result.
Qed.
Definition lambda_witness selected k n(ann:Term nat n)(body:Term nat(S n))d G B p h :=
 constructor_application ResourceAnalysisNative.ResourceAnalysisNative.abstraction
 [BranchingCarrier.BranchingCarrier.quote(encode_nat selected);BranchingCarrier.BranchingCarrier.quote(encode_nat k);BranchingCarrier.BranchingCarrier.quote(encode_nat(S k));
 BranchingCarrier.BranchingCarrier.quote(encode_term ann);BranchingCarrier.BranchingCarrier.quote(ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code k ann);
 BranchingCarrier.BranchingCarrier.quote(encode_term body);BranchingCarrier.BranchingCarrier.quote(ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code(S k)body);BranchingCarrier.BranchingCarrier.quote d;
 BranchingCarrier.BranchingCarrier.quote(ResourceContextOperations.ResourceContextOperations.encode_context G);BranchingCarrier.BranchingCarrier.quote(ResourceContextOperations.ResourceContextOperations.encode_context(ResourceAnalysisShift.ResourceAnalysisShift.shift_context(S k)G));
 BranchingCarrier.BranchingCarrier.quote B;p;BranchingCarrier.BranchingCarrier.quote(ResourceTyping.ResourceTyping.bound G);BranchingCarrier.BranchingCarrier.quote(ResourceContextOperations.ResourceContextOperations.encode_context(ResourceTyping.ResourceTyping.outer G));
 BranchingCarrier.BranchingCarrier.quote(ResourceContextOperations.ResourceContextOperations.encode_context(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k(ResourceTyping.ResourceTyping.outer G)));
 ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_successor_witness k;ResourceSourceLiftRealization.ResourceSourceLiftRealization.witness k ann;h;
 ResourceContextOperationRealization.ResourceContextOperationRealization.bound_witness G;ResourceContextOperationRealization.ResourceContextOperationRealization.bound_witness(ResourceAnalysisShift.ResourceAnalysisShift.shift_context(S k)G);
 ResourceContextOperationRealization.ResourceContextOperationRealization.outer_witness G;ResourceContextOperationRealization.ResourceContextOperationRealization.outer_witness(ResourceAnalysisShift.ResourceAnalysisShift.shift_context(S k)G)].
Lemma lambda_witness_typed selected k n(ann:Term nat n)(body:Term nat(S n))d G B p h :
 Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression ->
 Typed ε h(AnalysisAt selected(S k)(encode_term body)(ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code(S k)body)d G(ResourceAnalysisShift.ResourceAnalysisShift.shift_context(S k)G)B p) ->
 Typed ε(lambda_witness selected k n ann body d G B p h)
 (AnalysisAt selected k(encode_term(lam ann body))(ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code k(lam ann body))
 (ResourceTyping.ResourceTyping.rabs d)(ResourceTyping.ResourceTyping.outer G)(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k(ResourceTyping.ResourceTyping.outer G))(ResourceTyping.ResourceTyping.arrow(ResourceTyping.ResourceTyping.bound G)B)p).
Proof.
 intros Hp Hh.
 pose proof(ResourceContextOperationRealization.ResourceContextOperationRealization.bound_witness_typed(ResourceAnalysisShift.ResourceAnalysisShift.shift_context(S k)G))as Hb;rewrite ResourceAnalysisShift.ResourceAnalysisShift.shift_context_bound in Hb.
 pose proof(ResourceContextOperationRealization.ResourceContextOperationRealization.outer_witness_typed(ResourceAnalysisShift.ResourceAnalysisShift.shift_context(S k)G))as Ho;rewrite ResourceAnalysisShift.ResourceAnalysisShift.shift_context_outer in Ho.
 unfold lambda_witness;eapply constructor_application_typed.
 - cbn[ResourceAnalysisLift.ResourceAnalysisLift.lift_args ResourceAnalysisLift.ResourceAnalysisLift.lift_args_from List.app].
   do 11 named_quote;named_argument Hp;do 3 named_quote.
   named_argument(ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_successor_witness_typed k);named_argument(ResourceSourceLiftRealization.ResourceSourceLiftRealization.witness_typed ann k).
   named_argument Hh;named_argument(ResourceContextOperationRealization.ResourceContextOperationRealization.bound_witness_typed G);named_argument Hb;
   named_argument(ResourceContextOperationRealization.ResourceContextOperationRealization.outer_witness_typed G);named_argument Ho;constructor.
 - evaluate_result.
Qed.
Definition application_witness selected k n(f u:Term nat n)df ds G As B p D q h j :=
 constructor_application ResourceAnalysisNative.ResourceAnalysisNative.application
 [BranchingCarrier.BranchingCarrier.quote(encode_nat selected);BranchingCarrier.BranchingCarrier.quote(encode_nat k);
 BranchingCarrier.BranchingCarrier.quote(encode_term f);BranchingCarrier.BranchingCarrier.quote(ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code k f);BranchingCarrier.BranchingCarrier.quote(encode_term u);BranchingCarrier.BranchingCarrier.quote(ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code k u);
 BranchingCarrier.BranchingCarrier.quote df;BranchingCarrier.BranchingCarrier.quote(ResourceContextOperations.ResourceContextOperations.encode_context G);BranchingCarrier.BranchingCarrier.quote(ResourceContextOperations.ResourceContextOperations.encode_context(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k G));
 BranchingCarrier.BranchingCarrier.quote As;BranchingCarrier.BranchingCarrier.quote B;p;BranchingCarrier.BranchingCarrier.quote ds;BranchingCarrier.BranchingCarrier.quote(ResourceContextOperations.ResourceContextOperations.encode_context D);BranchingCarrier.BranchingCarrier.quote(ResourceContextOperations.ResourceContextOperations.encode_context(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k D));q;
 BranchingCarrier.BranchingCarrier.quote(ResourceContextOperations.ResourceContextOperations.encode_context(G++D));BranchingCarrier.BranchingCarrier.quote(ResourceContextOperations.ResourceContextOperations.encode_context(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k(G++D)));
 h;j;ResourceContextOperationRealization.ResourceContextOperationRealization.append_witness G D;ResourceContextOperationRealization.ResourceContextOperationRealization.append_witness(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k G)(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k D)].
Lemma application_witness_typed selected k n(f u:Term nat n)df ds G As B p D q h j :
 Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression -> Typed ε q InternalComparisonFolds.InternalComparisonFolds.expression ->
 Typed ε h(AnalysisAt selected k(encode_term f)(ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code k f)df G(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k G)(ResourceTyping.ResourceTyping.arrow As B)p) ->
 Typed ε j(ArgumentsAt selected k(encode_term u)(ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code k u)As ds D(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k D)q) ->
 Typed ε(application_witness selected k n f u df ds G As B p D q h j)
 (AnalysisAt selected k(encode_term(app f u))(ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code k(app f u))(ResourceTyping.ResourceTyping.rapp df ds)
 (G++D)(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k(G++D))B(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both p q)).
Proof.
 intros Hp Hq Hh Hj.
 pose proof(ResourceContextOperationRealization.ResourceContextOperationRealization.append_witness_typed(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k G)(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k D))as Ha.
 rewrite <-shift_context_app in Ha.
 unfold application_witness;eapply constructor_application_typed.
 - cbn[ResourceAnalysisLift.ResourceAnalysisLift.lift_args ResourceAnalysisLift.ResourceAnalysisLift.lift_args_from List.app].
   do 11 named_quote;named_argument Hp;do 3 named_quote;named_argument Hq;do 2 named_quote.
   named_argument Hh;named_argument Hj;named_argument(ResourceContextOperationRealization.ResourceContextOperationRealization.append_witness_typed G D);named_argument Ha;constructor.
 - evaluate_result.
Qed.
Definition nil_witness selected k n(u:Term nat n) := constructor_application ResourceAnalysisNative.ResourceAnalysisNative.nil
 [BranchingCarrier.BranchingCarrier.quote(encode_nat selected);BranchingCarrier.BranchingCarrier.quote(encode_nat k);BranchingCarrier.BranchingCarrier.quote(encode_term u);
 BranchingCarrier.BranchingCarrier.quote(ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code k u);ResourceSourceLiftRealization.ResourceSourceLiftRealization.witness k u].
Lemma nil_witness_typed selected k n(u:Term nat n) :
 Typed ε(nil_witness selected k n u)
 (ArgumentsAt selected k(encode_term u)(ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code k u)ResourceTyping.ResourceTyping.rnil ResourceTyping.ResourceTyping.rnil [] [](ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf(GuardedTables.GuardedTables.point true))).
Proof.
 unfold nil_witness;eapply constructor_application_typed.
 - cbn[ResourceAnalysisLift.ResourceAnalysisLift.lift_args ResourceAnalysisLift.ResourceAnalysisLift.lift_args_from List.app].
   do 4 named_quote;named_argument(ResourceSourceLiftRealization.ResourceSourceLiftRealization.witness_typed u k);constructor.
 - evaluate_result.
Qed.
Definition cons_witness selected k n(u:Term nat n)A As d ds G T p D q z b h j t :=
 constructor_application ResourceAnalysisNative.ResourceAnalysisNative.cons
 [BranchingCarrier.BranchingCarrier.quote(encode_nat selected);BranchingCarrier.BranchingCarrier.quote(encode_nat k);BranchingCarrier.BranchingCarrier.quote(encode_term u);BranchingCarrier.BranchingCarrier.quote(ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code k u);
 BranchingCarrier.BranchingCarrier.quote A;BranchingCarrier.BranchingCarrier.quote As;BranchingCarrier.BranchingCarrier.quote d;BranchingCarrier.BranchingCarrier.quote ds;BranchingCarrier.BranchingCarrier.quote(ResourceContextOperations.ResourceContextOperations.encode_context G);BranchingCarrier.BranchingCarrier.quote(ResourceContextOperations.ResourceContextOperations.encode_context(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k G));
 BranchingCarrier.BranchingCarrier.quote T;p;BranchingCarrier.BranchingCarrier.quote(ResourceContextOperations.ResourceContextOperations.encode_context D);BranchingCarrier.BranchingCarrier.quote(ResourceContextOperations.ResourceContextOperations.encode_context(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k D));q;
 BranchingCarrier.BranchingCarrier.quote(ResourceContextOperations.ResourceContextOperations.encode_context(G++D));BranchingCarrier.BranchingCarrier.quote(ResourceContextOperations.ResourceContextOperations.encode_context(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k(G++D)));z;b;
 h;j;t;ResourceContextOperationRealization.ResourceContextOperationRealization.append_witness G D;ResourceContextOperationRealization.ResourceContextOperationRealization.append_witness(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k G)(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k D)].
Lemma cons_witness_typed selected k n(u:Term nat n)A As d ds G T p D q z b h j t :
 Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression -> Typed ε q InternalComparisonFolds.InternalComparisonFolds.expression ->
 Typed ε z(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.ZipTerm(BranchingCarrier.BranchingCarrier.quote T)(BranchingCarrier.BranchingCarrier.quote A)) -> Typed ε b GuardedTables.GuardedTables.boolean ->
 Typed ε h(AnalysisAt selected k(encode_term u)(ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code k u)d G(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k G)T p) ->
 Typed ε j(ArgumentsAt selected k(encode_term u)(ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code k u)As ds D(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k D)q) ->
 Typed ε t(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.TraceTerm(BranchingCarrier.BranchingCarrier.quote T)(BranchingCarrier.BranchingCarrier.quote A)z b) ->
 Typed ε(cons_witness selected k n u A As d ds G T p D q z b h j t)
 (ArgumentsAt selected k(encode_term u)(ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code k u)(ResourceTyping.ResourceTyping.rcons A As)(ResourceTyping.ResourceTyping.rcons d ds)
 (G++D)(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k(G++D))(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both p(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf b))q)).
Proof.
 intros Hp Hq Hz Hb Hh Hj Ht.
 pose proof(ResourceContextOperationRealization.ResourceContextOperationRealization.append_witness_typed(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k G)(ResourceAnalysisShift.ResourceAnalysisShift.shift_context k D))as Ha.
 rewrite <-shift_context_app in Ha.
 unfold cons_witness;eapply constructor_application_typed.
 - cbn[ResourceAnalysisLift.ResourceAnalysisLift.lift_args ResourceAnalysisLift.ResourceAnalysisLift.lift_args_from List.app].
   do 11 named_quote;named_argument Hp;do 2 named_quote;named_argument Hq;do 2 named_quote.
   named_argument Hz;named_argument Hb;named_argument Hh;named_argument Hj;named_argument Ht;
   named_argument(ResourceContextOperationRealization.ResourceContextOperationRealization.append_witness_typed G D);named_argument Ha;constructor.
 - evaluate_result.
Qed.
End ResourceAnalysisLiftConstructorRealization.
Print Assumptions ResourceAnalysisLiftConstructorRealization.constant_witness_typed.
Print Assumptions ResourceAnalysisLiftConstructorRealization.variable_witness_typed.
Print Assumptions ResourceAnalysisLiftConstructorRealization.lambda_witness_typed.
Print Assumptions ResourceAnalysisLiftConstructorRealization.application_witness_typed.
Print Assumptions ResourceAnalysisLiftConstructorRealization.nil_witness_typed.
Print Assumptions ResourceAnalysisLiftConstructorRealization.cons_witness_typed.
