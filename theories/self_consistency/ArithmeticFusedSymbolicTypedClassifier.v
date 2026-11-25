(** The raw classifier square at a real nested return. Original typings
    supply all three required scopes; the intermediate and transformed
    substitutions are chosen internally. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedModelExistence ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedSourcePackets ArithmeticNormalCallBounds ArithmeticCallSyntax ArithmeticScopeCarrier ArithmeticTypingScopes
 ArithmeticModelCarrier ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceCopyDescent
 ArithmeticFusedSymbolicInnerApplication ArithmeticFusedSymbolicInnerClassifier ArithmeticFusedSymbolicClassifierCopies
 ArithmeticFusedSymbolicClassifierSquare ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSymbolicTypedClassifier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs := (nat -> term). Local Abbreviation rn := rename_term.
Local Abbreviation rs := ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext := ArithmeticSourceModelWitnesses.extends. Local Abbreviation pi := (binary TPi).
Local Abbreviation lam := (binary TLam). Local Abbreviation env := (binary GExtend). Local Abbreviation var := (unary TVar).
Local Abbreviation srt := (unary TSort).
Local Abbreviation raw P op xs := (fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation mod W R := (model W R (Succ W)).
Local Abbreviation typed := ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation box := ArithmeticOccurrenceRouteSteps.copy_tables.
Local Abbreviation orig := ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation ret := ArithmeticFusedSymbolicInnerApplication.returned.
Local Abbreviation result := ArithmeticFusedSymbolicClassifierCopies.output.
Local Abbreviation cut := ArithmeticScopeCarrier.scope_limit.
Local Abbreviation extra := ArithmeticFusedSymbolicClassifierCopies.bound.
Local Abbreviation fresh := ArithmeticFusedSymbolicClassifierSquare.fresh.
Local Abbreviation both := ArithmeticNormalCallBounds.both_head.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=constr:(and_right _ _ _ H) in get q].
Definition width P:=Add (normal_bound P)(syntax_bound P).
Definition size P:=cut (width P).
Lemma size_ren P f:rn f (size P)=size (rename_parameters f P).
Proof. unfold size;rewrite ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Definition input P p := And (typed P (p 6)(p 15)(p 10)(p 16))
 (And (typed P (Succ(p 6))(p 17)(p 9)(p 18))
 (And (typed P (Succ(Succ(p 6)))(p 19)(p 8)(p 20))
 (And (raw P Shift [Succ Zero;p 7;p 8])(raw P Substitute [Zero;p 9;p 8;p 11])))).
Lemma input_ren P p f : rename_formula f (input P p)=input (rename_parameters f P)(rs f p).
Proof. unfold input;cbn [rename_formula];rewrite !ArithmeticTypedEnvironmentSyntax.typing_rename,!fact_rename;reflexivity. Qed.
Definition tables (p:fs) W R i:=match i with 0=>W|1=>R|_=>p i end.
Definition prepared G P p W R Z H (m:derives G (conditions P))(mr:derives G (mod W R))
 (mn:derives G (ArithmeticNormalizedFacts.model Z R (Succ W) H (Succ Z)))
 (price:derives G (Le (size P) W))(budget:derives G (Le (both(width P)(width P)) Z))(I:derives G (input P p)):
 derives G (ArithmeticFusedSymbolicClassifierCopies.base (tables p W R)).
Proof.
 pose (sc:=fun n D t A (T:derives G (typed P n D t A))=>and_left _ _ _ (and_right _ _ _
 (ArithmeticTypingScopes.typing_scopes G (normal_bound P)(syntax_bound P) W Z (syntax_table P) R (normal_table P) H
   n D t A price budget (original_model _ _ m) mr (normal_model _ _ m) mn T))).
 pose (source:=ArithmeticScopeCarrier.carrier_bound G (width P) W price).
 pose (incl:=transitive G (syntax_bound P)(width P) W (ArithmeticDigitBounds.extend_left _ _ _) source).
 pose (lift:=fun op xs=>ArithmeticModelCarrier.original_fact G (syntax_bound P) W (syntax_table P) R op xs incl (original_model _ _ m) mr).
 repeat first [eapply (sc _ (p 15) _ (p 16));get I|eapply (sc _ (p 17) _ (p 18));get I|eapply (sc _ (p 19) _ (p 20));get I|apply lift;get I|apply and_intro].
Qed.
Definition norm G W R Z F (go:forall K f H,ext G K f->derives K (ArithmeticNormalizedFacts.model (rn f Z)(rn f R)(Succ(rn f W)) H (Succ(rn f Z)))->derives K (rename_formula f F)):derives G F.
Proof.
 eapply ex_elim;[exact (ArithmeticNormalizedModelExistence.exists_model G Z R (Succ W)(Succ Z))|].
 match goal with |-derives (?A::?J) _=>exact (go (A::J) S (Var 0)(ArithmeticSourceModelWitnesses.under_binder G A)(and_right _ _ _ (here J A))) end.
Defined.
Lemma both_ren n t f:rn f (both n t)=both (rn f n)(rn f t).
Proof. unfold both,ArithmeticNormalizedProgram.query;cbn [rename_term];rewrite !ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Theorem construct G P p F (m:derives G (conditions P))(i:derives G (input P p))(go:result G p (extra(size P)) F):derives G F.
Proof.
 eapply (fresh G (size P));intros J f R mv mr. rewrite size_ren in mr.
 pose (Q:=rename_parameters f P).
 eapply (norm J (size Q) R (both(width Q)(width Q)));intros K g H mg mh.
 pose (O:=rename_parameters g Q). pose (q:=rs g (rs f p)).
 pose proof (mg _ (mv _ m)) as mm;rewrite !conditions_rename in mm.
 pose proof (mg _ (mv _ i)) as ii;rewrite !input_ren in ii.
 pose proof (mg _ mr) as m0;rewrite model_rename,size_ren in m0.
 rewrite both_ren,size_ren in mh.
 pose (C:=prepared K O q (size O)(rn g R)(both(width O)(width O)) H mm m0 mh (reflexive _ _)(reflexive _ _) ii).
 eapply (ArithmeticFusedSymbolicClassifierCopies.construct K (tables q (size O)(rn g R)) _ m0 C).
 pose (ap:=ArithmeticFusedSymbolicClassifierCopies.move_output G p (extra(size P)) F J f mv go).
 pose (bp:=ArithmeticFusedSymbolicClassifierCopies.move_output J (rs f p) (rn f (extra(size P))) (rename_formula f F) K g mg ap).
 rewrite !ArithmeticFusedSymbolicClassifierCopies.bound_ren,!size_ren in bp;exact bp.
Qed.
Definition data E A B body n c x (v:fs) i:=match i with
 |6=>n|7=>B|8=>v 1|9=>x|10=>lam A body|11=>v 6|15=>E|16=>pi A B
 |17=>env E (pi A B)|18=>v 0|19=>env (env E (pi A B))(v 0)|20=>srt(v 4)|_=>c end.
Theorem at_return G X p s z n E A B c x U V v body r d w m u a F
 (model0:derives G (conditions(obs X)))(copy:derives G (ArithmeticOccurrenceCopyDescent.models(box p)))
 (source:derives G (orig X (Succ n)(env E (pi A B))(var c) x (pi U V) v))
 (lambda:derives G (typed (obs X) n E (lam A body)(pi A B)))
 (hit:derives G (ret p s z c Zero body r x (v 12) n d w m u a))
 (go:result G (data E A B body n c x v)(extra(size(obs X))) F):derives G F.
Proof.
 pose (basis:=ArithmeticFusedSymbolicInnerClassifier.at_return G X p s z n E A B c x U V v body r d w m u a model0 copy source hit).
 pose (t:=and_left _ _ _ (and_right _ _ _ source)).
 eapply (construct G (obs X) (data E A B body n c x v) F);[exact model0| |exact go].
 apply and_intro;[exact lambda|apply and_intro;[get t|apply and_intro;[get t|apply and_intro;get basis]]].
Qed.
End ArithmeticFusedSymbolicTypedClassifier.
Print Assumptions ArithmeticFusedSymbolicTypedClassifier.at_return.
