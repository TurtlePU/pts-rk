(** Literal Wf/Typing rules with local assignment bounds. The original
    recursive and external premises remain unchanged. Numeric values are bounded
    by their actual numeral codes, so the whole syntax carrier need not fit
    inside the auxiliary typing carrier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticPairDeductions
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax
  ArithmeticBinaryConstructors ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedConstruction ArithmeticTypedSortRule ArithmeticAuxiliaryTypingConstructors.
Module ArithmeticTypingLocalConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticPairDeductions.ArithmeticPairDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
  ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticNormalizedConstruction.ArithmeticNormalizedConstruction.

Definition type_sort_code G W T n D t a
 (HF:derives G (fact T (Succ W) Typing [n;D;t;unary TSort a])) : derives G (Le a W).
Proof. eapply transitive;[apply forget_successor,right_bound|
 exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Typing [n;D;t;unary TSort a] 3 HF)]. Defined.
Definition head_unary_code G W op xs j tag a
 (E:nth j xs Zero=unary tag a)
 (HB:derives G (Le (invoke op xs) W)) : derives G (Le a W).
Proof. eapply transitive with (t:=unary tag a);[apply forget_successor,right_bound|].
 eapply transitive;[rewrite <- E;exact (call_field G op xs j)|exact HB]. Defined.
Definition wf_empty G V W R T  (HM:derives G (model W R (Succ V) T (Succ W)))


  (HW:derives G (Le (query Wf [Zero;atom GEmpty]) W)) :
  derives G (fact T (Succ W) Wf [Zero;atom GEmpty]).
Proof.
  eapply (instance G wf_empty 24 W R (Succ V) T (fun _=>Zero));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros z Hz;cbn in Hz;exfalso;lia.
  - apply eq_reflexivity.
  - apply eq_reflexivity.
  - apply eq_reflexivity.
Defined.

Definition wf_extension G V W R T n D A a v (HM:derives G (model W R (Succ V) T (Succ W)))
  (MR:derives G (ArithmeticCheckerFacts.model V R (Succ V)))
  (HA:derives G (fact T (Succ W) Typing [n;D;A;unary TSort a]))
  (HN:derives G (fact T (Succ W) Normal [n;A]))
  (HV:derives G (ArithmeticCheckerFacts.fact R (Succ V) Natural [a;v]))
  (HW:derives G (Le (query Wf [Succ n;binary GExtend D A]) W)) :
  derives G (fact T (Succ W) Wf [Succ n;binary GExtend D A]).
Proof.
  eapply (instance G wf_extend 25 W R (Succ V) T (fun z=>match z with 0=>n|1=>D|2=>A|3=>a|_=>v end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|[|[|[|z]]]]] Hz;try (cbn in Hz;exfalso;lia).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Typing [n;D;A;unary TSort a] 0 HA).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Typing [n;D;A;unary TSort a] 1 HA).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Typing [n;D;A;unary TSort a] 2 HA).
    + eapply transitive;[apply forget_successor,right_bound|exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Typing [n;D;A;unary TSort a] 3 HA)].
    + eapply transitive;[exact (ArithmeticTypedSortRule.numeral_value G V R a v MR HV)|exact (type_sort_code G W T n D A a HA)].
  - apply eq_reflexivity.
  - change (derives G (And (inst (query Typing [n;D;A;unary TSort a]) (predicate T (Succ W))) (And (inst (query Normal [n;A]) (predicate T (Succ W))) (Eq Zero Zero))));rewrite !predicate_inst.
    apply and_intro;[exact HA|].
    apply and_intro;[exact HN|].
    apply eq_reflexivity.
  - change (derives G (And (inst (invoke Natural [a;v]) (predicate R (Succ V))) (Eq Zero Zero)));rewrite !predicate_inst.
    apply and_intro;[exact HV|].
    apply eq_reflexivity.
Defined.

Definition variable G V W R T n D a i A (HM:derives G (model W R (Succ V) T (Succ W)))
  (HD:derives G (fact T (Succ W) Wf [n;D]))
  (HN:derives G (ArithmeticCheckerFacts.fact R (Succ V) Natural [a;i]))
  (HL:derives G (ArithmeticCheckerFacts.fact R (Succ V) Lookup [D;i;A]))
  (HG:derives G (Le (Succ i) n))
  (HW:derives G (Le (query Typing [n;D;unary TVar a;A]) W)) :
  derives G (fact T (Succ W) Typing [n;D;unary TVar a;A]).
Proof.
  eapply (instance G typing_variable 27 W R (Succ V) T (fun z=>match z with 0=>n|1=>D|2=>a|3=>i|_=>A end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|[|[|[|z]]]]] Hz;try (cbn in Hz;exfalso;lia).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Wf [n;D] 0 HD).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Wf [n;D] 1 HD).
    + eapply (head_unary_code G W (slot Typing) [n;D;unary TVar a;A] 2 TVar a);[reflexivity|exact HW].
    + eapply transitive;[apply forget_successor;exact HG|exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Wf [n;D] 0 HD)].
    + eapply transitive;[exact (call_field G (slot Typing) [n;D;unary TVar a;A] 3)|exact HW].
  - change (derives G (And (Le (Succ i) n) (Eq Zero Zero)));apply and_intro;[exact HG|apply eq_reflexivity].
  - change (derives G (And (inst (query Wf [n;D]) (predicate T (Succ W))) (Eq Zero Zero)));rewrite !predicate_inst.
    apply and_intro;[exact HD|].
    apply eq_reflexivity.
  - change (derives G (And (inst (invoke Natural [a;i]) (predicate R (Succ V))) (And (inst (invoke Lookup [D;i;A]) (predicate R (Succ V))) (Eq Zero Zero))));rewrite !predicate_inst.
    apply and_intro;[exact HN|].
    apply and_intro;[exact HL|].
    apply eq_reflexivity.
Defined.

Definition product G V W R T n D Ann B A d a av b bv c cv (HM:derives G (model W R (Succ V) T (Succ W)))
  (MR:derives G (ArithmeticCheckerFacts.model V R (Succ V)))
  (HAnn:derives G (fact T (Succ W) Typing [n;D;Ann;unary TSort a]))
  (HR:derives G (fact T (Succ W) ReadN [n;Ann;d;A]))
  (HB:derives G (fact T (Succ W) Typing [Succ n;binary GExtend D A;B;unary TSort b]))
  (HA:derives G (ArithmeticCheckerFacts.fact R (Succ V) Natural [a;av]))
  (HC:derives G (ArithmeticCheckerFacts.fact R (Succ V) Natural [b;bv]))
  (HN:derives G (ArithmeticCheckerFacts.fact R (Succ V) Natural [c;cv]))
  (HX:derives G (ArithmeticCheckerFacts.fact R (Succ V) Maximum [Succ av;bv;cv]))
  (HW:derives G (Le (query Typing [n;D;binary TPi Ann B;unary TSort c]) W)) :
  derives G (fact T (Succ W) Typing [n;D;binary TPi Ann B;unary TSort c]).
Proof.
  pose proof (type_sort_code G W T n D Ann a HAnn) as Ba.
  pose proof (type_sort_code G W T (Succ n) (binary GExtend D A) B b HB) as Bb.
  assert (Bc:derives G (Le c W)).
  { eapply (head_unary_code G W (slot Typing) [n;D;binary TPi Ann B;unary TSort c] 3 TSort c);[reflexivity|exact HW]. }
  eapply (instance G typing_product 28 W R (Succ V) T (fun z=>match z with 0=>n|1=>D|2=>Ann|3=>B|4=>A|5=>d|6=>a|7=>av|8=>b|9=>bv|10=>c|_=>cv end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|[|[|[|[|[|[|[|[|[|[|z]]]]]]]]]]]] Hz;try (cbn in Hz;exfalso;lia).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Typing [n;D;Ann;unary TSort a] 0 HAnn).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Typing [n;D;Ann;unary TSort a] 1 HAnn).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Typing [n;D;Ann;unary TSort a] 2 HAnn).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Typing [Succ n;binary GExtend D A;B;unary TSort b] 2 HB).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T ReadN [n;Ann;d;A] 3 HR).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T ReadN [n;Ann;d;A] 2 HR).
    + exact Ba.
    + eapply transitive;[exact (ArithmeticTypedSortRule.numeral_value G V R a av MR HA)|exact Ba].
    + exact Bb.
    + eapply transitive;[exact (ArithmeticTypedSortRule.numeral_value G V R b bv MR HC)|exact Bb].
    + exact Bc.
    + eapply transitive;[exact (ArithmeticTypedSortRule.numeral_value G V R c cv MR HN)|exact Bc].
  - apply eq_reflexivity.
  - change (derives G (And (inst (query Typing [n;D;Ann;unary TSort a]) (predicate T (Succ W))) (And (inst (query ReadN [n;Ann;d;A]) (predicate T (Succ W))) (And (inst (query Typing [Succ n;binary GExtend D A;B;unary TSort b]) (predicate T (Succ W))) (Eq Zero Zero)))));rewrite !predicate_inst.
    apply and_intro;[exact HAnn|].
    apply and_intro;[exact HR|].
    apply and_intro;[exact HB|].
    apply eq_reflexivity.
  - change (derives G (And (inst (invoke Natural [a;av]) (predicate R (Succ V))) (And (inst (invoke Natural [b;bv]) (predicate R (Succ V))) (And (inst (invoke Natural [c;cv]) (predicate R (Succ V))) (And (inst (invoke Maximum [Succ av;bv;cv]) (predicate R (Succ V))) (Eq Zero Zero))))));rewrite !predicate_inst.
    apply and_intro;[exact HA|].
    apply and_intro;[exact HC|].
    apply and_intro;[exact HN|].
    apply and_intro;[exact HX|].
    apply eq_reflexivity.
Defined.

Definition lambda G V W R T n D Ann t A B d a av b bv (HM:derives G (model W R (Succ V) T (Succ W)))
  (MR:derives G (ArithmeticCheckerFacts.model V R (Succ V)))
  (HAnn:derives G (fact T (Succ W) Typing [n;D;Ann;unary TSort a]))
  (HR:derives G (fact T (Succ W) ReadN [n;Ann;d;A]))
  (HA:derives G (fact T (Succ W) Typing [n;D;A;unary TSort a]))
  (HB:derives G (fact T (Succ W) Typing [Succ n;binary GExtend D A;B;unary TSort b]))
  (HN:derives G (fact T (Succ W) Normal [Succ n;B]))
  (HT:derives G (fact T (Succ W) Typing [Succ n;binary GExtend D A;t;B]))
  (HNa:derives G (ArithmeticCheckerFacts.fact R (Succ V) Natural [a;av]))
  (HNb:derives G (ArithmeticCheckerFacts.fact R (Succ V) Natural [b;bv]))
  (HW:derives G (Le (query Typing [n;D;binary TLam Ann t;binary TPi A B]) W)) :
  derives G (fact T (Succ W) Typing [n;D;binary TLam Ann t;binary TPi A B]).
Proof.
  pose proof (type_sort_code G W T n D Ann a HAnn) as Ba.
  pose proof (type_sort_code G W T (Succ n) (binary GExtend D A) B b HB) as Bb.
  eapply (instance G typing_lambda 29 W R (Succ V) T (fun z=>match z with 0=>n|1=>D|2=>Ann|3=>t|4=>A|5=>B|6=>d|7=>a|8=>av|9=>b|_=>bv end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|[|[|[|[|[|[|[|[|[|z]]]]]]]]]]] Hz;try (cbn in Hz;exfalso;lia).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Typing [n;D;Ann;unary TSort a] 0 HAnn).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Typing [n;D;Ann;unary TSort a] 1 HAnn).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Typing [n;D;Ann;unary TSort a] 2 HAnn).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Typing [Succ n;binary GExtend D A;t;B] 2 HT).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Typing [n;D;A;unary TSort a] 2 HA).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Typing [Succ n;binary GExtend D A;B;unary TSort b] 2 HB).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T ReadN [n;Ann;d;A] 2 HR).
    + exact Ba.
    + eapply transitive;[exact (ArithmeticTypedSortRule.numeral_value G V R a av MR HNa)|exact Ba].
    + exact Bb.
    + eapply transitive;[exact (ArithmeticTypedSortRule.numeral_value G V R b bv MR HNb)|exact Bb].
  - apply eq_reflexivity.
  - change (derives G (And (inst (query Typing [n;D;Ann;unary TSort a]) (predicate T (Succ W))) (And (inst (query ReadN [n;Ann;d;A]) (predicate T (Succ W))) (And (inst (query Typing [n;D;A;unary TSort a]) (predicate T (Succ W))) (And (inst (query Typing [Succ n;binary GExtend D A;B;unary TSort b]) (predicate T (Succ W))) (And (inst (query Normal [Succ n;B]) (predicate T (Succ W))) (And (inst (query Typing [Succ n;binary GExtend D A;t;B]) (predicate T (Succ W))) (Eq Zero Zero))))))));rewrite !predicate_inst.
    apply and_intro;[exact HAnn|].
    apply and_intro;[exact HR|].
    apply and_intro;[exact HA|].
    apply and_intro;[exact HB|].
    apply and_intro;[exact HN|].
    apply and_intro;[exact HT|].
    apply eq_reflexivity.
  - change (derives G (And (inst (invoke Natural [a;av]) (predicate R (Succ V))) (And (inst (invoke Natural [b;bv]) (predicate R (Succ V))) (Eq Zero Zero))));rewrite !predicate_inst.
    apply and_intro;[exact HNa|].
    apply and_intro;[exact HNb|].
    apply eq_reflexivity.
Defined.

Definition application G V W R T n D f u A B C du U a av b bv dc s (HM:derives G (model W R (Succ V) T (Succ W)))
  (MR:derives G (ArithmeticCheckerFacts.model V R (Succ V)))
  (HF:derives G (fact T (Succ W) Typing [n;D;f;binary TPi A B]))
  (HU:derives G (fact T (Succ W) Typing [n;D;u;A]))
  (HUN:derives G (fact T (Succ W) Typing [n;D;U;A]))
  (HA:derives G (fact T (Succ W) Typing [n;D;A;unary TSort a]))
  (HB:derives G (fact T (Succ W) Typing [Succ n;binary GExtend D A;B;unary TSort b]))
  (HC:derives G (fact T (Succ W) Typing [n;D;C;unary TSort b]))
  (HN:derives G (fact T (Succ W) Normal [n;C]))
  (HR:derives G (fact T (Succ W) ReadN [n;u;du;U]))
  (HS:derives G (fact T (Succ W) ReadN [n;s;dc;C]))
  (HNa:derives G (ArithmeticCheckerFacts.fact R (Succ V) Natural [a;av]))
  (HNb:derives G (ArithmeticCheckerFacts.fact R (Succ V) Natural [b;bv]))
  (HSub:derives G (ArithmeticCheckerFacts.fact R (Succ V) Substitute [Zero;U;B;s]))
  (HW:derives G (Le (query Typing [n;D;binary TApp f u;C]) W)) :
  derives G (fact T (Succ W) Typing [n;D;binary TApp f u;C]).
Proof.
  pose proof (type_sort_code G W T n D A a HA) as Ba.
  pose proof (type_sort_code G W T (Succ n) (binary GExtend D A) B b HB) as Bb.
  eapply (instance G typing_application 30 W R (Succ V) T (fun z=>match z with 0=>n|1=>D|2=>f|3=>u|4=>A|5=>B|6=>C|7=>du|8=>U|9=>a|10=>av|11=>b|12=>bv|13=>dc|_=>s end));
    [reflexivity|exact HM| |apply eq_reflexivity| | | |exact HW].
  - intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|z]]]]]]]]]]]]]]] Hz;try (cbn in Hz;exfalso;lia).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Typing [n;D;f;binary TPi A B] 0 HF).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Typing [n;D;f;binary TPi A B] 1 HF).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Typing [n;D;f;binary TPi A B] 2 HF).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Typing [n;D;u;A] 2 HU).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Typing [n;D;A;unary TSort a] 2 HA).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Typing [Succ n;binary GExtend D A;B;unary TSort b] 2 HB).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Typing [n;D;C;unary TSort b] 2 HC).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T ReadN [n;u;du;U] 2 HR).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T ReadN [n;u;du;U] 3 HR).
    + exact Ba.
    + eapply transitive;[exact (ArithmeticTypedSortRule.numeral_value G V R a av MR HNa)|exact Ba].
    + exact Bb.
    + eapply transitive;[exact (ArithmeticTypedSortRule.numeral_value G V R b bv MR HNb)|exact Bb].
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T ReadN [n;s;dc;C] 2 HS).
    + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T ReadN [n;s;dc;C] 1 HS).
  - apply eq_reflexivity.
  - change (derives G (And (inst (query Typing [n;D;f;binary TPi A B]) (predicate T (Succ W))) (And (inst (query Typing [n;D;u;A]) (predicate T (Succ W))) (And (inst (query Typing [n;D;U;A]) (predicate T (Succ W))) (And (inst (query Typing [n;D;A;unary TSort a]) (predicate T (Succ W))) (And (inst (query Typing [Succ n;binary GExtend D A;B;unary TSort b]) (predicate T (Succ W))) (And (inst (query Typing [n;D;C;unary TSort b]) (predicate T (Succ W))) (And (inst (query Normal [n;C]) (predicate T (Succ W))) (And (inst (query ReadN [n;u;du;U]) (predicate T (Succ W))) (And (inst (query ReadN [n;s;dc;C]) (predicate T (Succ W))) (Eq Zero Zero)))))))))));rewrite !predicate_inst.
    apply and_intro;[exact HF|].
    apply and_intro;[exact HU|].
    apply and_intro;[exact HUN|].
    apply and_intro;[exact HA|].
    apply and_intro;[exact HB|].
    apply and_intro;[exact HC|].
    apply and_intro;[exact HN|].
    apply and_intro;[exact HR|].
    apply and_intro;[exact HS|].
    apply eq_reflexivity.
  - change (derives G (And (inst (invoke Natural [a;av]) (predicate R (Succ V))) (And (inst (invoke Natural [b;bv]) (predicate R (Succ V))) (And (inst (invoke Substitute [Zero;U;B;s]) (predicate R (Succ V))) (Eq Zero Zero)))));rewrite !predicate_inst.
    apply and_intro;[exact HNa|].
    apply and_intro;[exact HNb|].
    apply and_intro;[exact HSub|].
    apply eq_reflexivity.
Defined.

End ArithmeticTypingLocalConstructors.
Print Assumptions ArithmeticTypingLocalConstructors.wf_empty.
Print Assumptions ArithmeticTypingLocalConstructors.wf_extension.
Print Assumptions ArithmeticTypingLocalConstructors.variable.
Print Assumptions ArithmeticTypingLocalConstructors.product.
Print Assumptions ArithmeticTypingLocalConstructors.lambda.
Print Assumptions ArithmeticTypingLocalConstructors.application.
