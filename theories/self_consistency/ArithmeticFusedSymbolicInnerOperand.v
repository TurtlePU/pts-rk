(** Link the ordinary operand from the classifier square to the exact
    intermediate argument of the nested call. Its remaining observed sweeps
    have the recorded prefix length and begin at the named ordinary copy. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticCallSyntax
 ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteLive ArithmeticOccurrenceCopyDescent
 ArithmeticOccurrenceCopyCarrier ArithmeticOccurrenceRouteObservers ArithmeticOccurrenceRouteAlternatives ArithmeticOccurrenceVariableAction
 ArithmeticLiftedPassStorage ArithmeticLiftedPassConstructors ArithmeticLiftedPassProgram ArithmeticLiftedPassAgreementEffects
 ArithmeticSharedApplicationReturn ArithmeticTypedRetainedRoute ArithmeticTypedVariableRoute ArithmeticFirstApplicationReturn
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedSymbolicSingleRoute ArithmeticFusedSymbolicInnerApplication.
Module ArithmeticFusedSymbolicInnerOperand.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation live:=ArithmeticOccurrenceRouteLive.live. Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables.
Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation obs:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation seed:=ArithmeticFusedSymbolicSingleRoute.seed. Local Abbreviation code:=ArithmeticOccurrenceRoutes.code.
Local Abbreviation width:=ArithmeticOccurrenceRouteBudget.width.
Local Abbreviation returned:=ArithmeticFusedSymbolicInnerApplication.returned.
Local Abbreviation share:=ArithmeticSharedApplicationReturn.shared.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=constr:(and_right _ _ _ H) in get q].
Definition state (p q:fs) z H n x l U e i:=match i with 8=>obs p 2|9=>obs p 3|10=>obs p 4|11=>obs p 5
 |12=>z|13=>H|14=>Succ n|15=>x|16=>l|17=>Zero|18=>U|19=>e|20=>n|_=>q i end.
Definition init G p q o z B H n x l U e w (shared:derives G (share p q o z B H))
 (passes:derives G (ArithmeticLiftedPassConstructors.tables(obs p)))(inc:derives G (Le n z))
 (small:derives G (Le(Succ w)(Exp(width z))))(word:derives G (Eq w(code Zero U e))):
 derives G (seed (state p q z H n x l U e)).
Proof.
 apply and_intro;[get shared|apply and_intro].
 - eapply ArithmeticTypedRetainedRoute.replace_model;[apply symmetry;get shared|apply symmetry;get shared|exact passes].
 - pose (i:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ shared))).
   apply and_intro;[eapply and_left;eapply and_right;exact i|apply and_intro;[apply eq_reflexivity|apply and_intro;[|exact inc]]].
   eapply left_equality;[apply successor;exact word|exact small].
Defined.
Definition outcome (q:fs) z n t l U e x c d m u a:=And (cp(box q) Zero U e t l x c)(live q z d Zero n x c m u a).
Theorem from_path G p q o z B H n t l U e x W R w d m u a F
 (shared:derives G (share p q o z B H))(passes:derives G (ArithmeticLiftedPassConstructors.tables(obs p)))
 (small:derives G (Le(Succ w)(Exp(width z))))(word:derives G (Eq w(code Zero U e)))
 (cost:derives G (Le(Succ d) H))(route:derives G (live q z (Succ d) w (Succ n)t l m u a))
 (raw:derives G (model W R (Succ W)))(delta:derives G (fact R (Succ W) Substitute [Zero;U;t;x]))
 (go:forall K f label,ext G K f->derives K (outcome (ren f q)(rn f z)(rn f n)(rn f t)(rn f l)(rn f U)(rn f e)(rn f x) label
    (rn f d)(rn f m)(rn f u)(rn f a))->derives K (rename_formula f F)):derives G F.
Proof.
 pose (p0:=state p q z H n t l U e).
 pose (bounds:=and_left _ _ _ (and_right _ _ _ route)).
 pose (M:=init G p q o z B H n t l U e w shared passes (ArithmeticCallBounds.forget_successor G n z ltac:(get bounds)) small word).
 pose (hit:=ArithmeticFusedSymbolicSingleRoute.split_at G p0 (Succ d) w m u a M cost ltac:(do 3 eapply and_right;exact route) word).
 eapply (ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedSymbolicSingleRoute.lang G true p0 (Succ d) w m u a);[exact hit|].
 intros K f s mv b dat.
 pose proof (mv _ M) as mm;rewrite ArithmeticFusedSymbolicSingleRoute.seed_ren in mm.
 pose proof (mv _ raw) as mr;rewrite model_rename in mr.
 pose proof (mv _ delta) as dd;rewrite fact_rename in dd.
 pose (copy:=and_left _ _ _ (and_right _ _ _ dat)).
 pose (mx:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ mm))).
 pose (same:=ArithmeticLiftedPassAgreementEffects.raw K (rn f(q 3))(rn f(q 2))(rn f W)(rn f R)(rn f U)(rn f t)(s 1)(rn f x)
 (and_left _ _ _ mx) mr (and_left _ _ _ copy) dd).
 pose (len:=imp_elim _ _ _ (arithmetic _ _ (successor_injective _ _))(and_left _ _ _ dat)).
 eapply (go K f (s 2) mv);apply and_intro.
 - apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact copy]|eapply and_right;exact copy];
   repeat first [split|exact tt|apply eq_reflexivity|exact same].
 - pose (prior:=and_right _ _ _ (and_right _ _ _ dat)).
   pose (path:=ArithmeticTypedVariableRoute.change_source K (ren f q)(rn f z)(s 0) Zero (rn f n)(s 1)(s 2)(rn f n)(rn f x)(s 2)
     (rn f m)(rn f u)(rn f a)(eq_reflexivity _ _) same (eq_reflexivity _ _) prior).
   apply and_intro;[|apply and_intro;[get path|apply and_intro;[get path|]]].
   + eapply right_equality;[apply exponential,multiplication_right,symmetry;exact len|get path].
   + eapply ArithmeticFactTransport.transport;[|do 3 eapply and_right;exact path];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;exact len].
Qed.
Theorem at_return G p q o z B H n c body stamp x l U e y W R w d m u a s F
 (shared:derives G (share p q o z B H))(passes:derives G (ArithmeticLiftedPassConstructors.tables(obs p)))
 (small:derives G (Le(Succ w)(Exp(width z))))(word:derives G (Eq w(code Zero U e)))(cost:derives G (Le d H))
 (hit:derives G (returned q s z c Zero body stamp x l n d w m u a))
 (raw:derives G (model W R (Succ W)))(delta:derives G (fact R (Succ W) Substitute [Zero;U;x;y]))
 (go:forall K f label,ext G K f->derives K (outcome (ren f q)(rn f z)(rn f n)(rn f x)(rn f l)(rn f U)(rn f e)(rn f y) label
    (rn f(s 18))(rn f n)(rn f(s 8))(rn f(s 10)))->derives K (rename_formula f F)):derives G F.
Proof.
 eapply (from_path G p q o z B H n x l U e y W R w (s 18) n (s 8)(s 10));
 [exact shared|exact passes|exact small|exact word|eapply transitive;[get hit|exact cost]|get hit|exact raw|exact delta|exact go].
Qed.
End ArithmeticFusedSymbolicInnerOperand.
Print Assumptions ArithmeticFusedSymbolicInnerOperand.at_return.
