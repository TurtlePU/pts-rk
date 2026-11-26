(** An initial neutral operator copied to a lambda at any binder depth
    is the lifted preceding operand. The original variable's product
    grades are those of the declaration at the head of the typed prefix. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticDomainSyntax ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationTransport ArithmeticSelectedProductRoot ArithmeticSelectedProductPrefix
 ArithmeticRankedLookupInterfaces ArithmeticTypingOffsetParameters ArithmeticFusedSelectedContext ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryLambda
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyChoice ArithmeticOccurrenceRouteAlternatives ArithmeticOccurrenceCopyDescent ArithmeticOriginalApplicationOccurrences
 ArithmeticWorkerBodyLabelledLambda ArithmeticVariableIndexObservation ArithmeticParallelHistorySortAgreement ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticCapturedBetaEndpoint ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedContextGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation pos:=ArithmeticFusedSelectedContext.position. Local Abbreviation ctx:=ArithmeticFusedSelectedContext.state. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation root:=ArithmeticSelectedProductRoot.root. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation var:=(unary TVar).
Local Abbreviation typed:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation num:=ArithmeticWorkerBodyLabelledLambda.number.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Ltac field H:=first[exact H|exact(and_left _ _ _ H)|let q:=constr:(and_right _ _ _ H) in field q].
Definition named G P (b:fs) N E k t T z (M:derives G(conditions P))(C:derives G(cm b))(ch:derives G(picked b k t))(ty:derives G(typed P N E t T))
 (go:forall J f c,mv G J f->derives J(typed(rename_parameters f P)(rn f N)(rn f E)(var c)(rn f T))->
 derives J(num(rename_parameters f P)c(rn f k))->derives J(rename_formula f z)):derives G z.
Proof.
 eapply (ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyChoice.language G true b k t Zero Zero Zero _ ch).
 intros J f s m _ name;pose (Y:=rename_parameters f P).
 pose proof(m _ M)as mm;rewrite conditions_rename in mm.
 pose proof(m _ ty)as tt0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in tt0.
 assert (tt1:derives J(typed Y(rn f N)(rn f E)(var(s 0))(rn f T))) by
 (eapply ArithmeticFactTransport.transport;[|exact tt0];repeat first[split|exact tt|apply eq_reflexivity|eapply and_left;exact name]).
 pose (nn:=and_right _ _ _ name).
 eapply (ArithmeticVariableIndexObservation.observe J Y(rn f N)(rn f E)(s 0)(rn f T)_ mm tt1);intros K g j mg natj.
 pose proof (mg _ tt1)as typ;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in typ.
 pose proof (mg _ mm)as mk;rewrite conditions_rename in mk.
 pose proof (mg _ (m _ (and_left _ _ _ C)))as model;rewrite !ArithmeticCheckerFacts.model_rename in model.
 assert (stored:derives J(ArithmeticCheckerFacts.fact(rn f(b 1))(Succ(rn f(b 0))) Natural [s 0;rn f k])) by exact nn.
 pose proof(mg _ stored)as natk;rewrite ArithmeticCheckerFacts.fact_rename in natk.
 pose (W:=rename_parameters g Y);pose (eq:=ArithmeticParallelHistorySortAgreement.number K (syntax_bound W)(syntax_table W)(rn g(rn f(b 0)))(rn g(rn f(b 1)))
 (rn g(s 0))(rn g(s 0))j(rn g(rn f k))(original_model _ _ mk)model(eq_reflexivity _ _)natj natk).
 assert(nat0:derives K(num W (rn g(s 0))(rn g(rn f k)))) by
 (eapply ArithmeticFactTransport.transport;[|exact natj];repeat first[split|exact tt|apply eq_reflexivity|exact eq]).
 rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply(go K (fun i=>g(f i))(rn g(s 0))(ArithmeticSourceStageSelection.compose _ _ _ _ _ m mg)).
 - unfold Y in typ;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in typ;exact typ.
 - unfold W,Y in nat0;rewrite ArithmeticCapturedBetaEndpoint.model_comp,rename_term_comp in nat0;exact nat0.
Qed.
Theorem at_copy G X P w N E k n x f arg T o t l U V c cv a i b j
 (M:derives G(ready X))(C:derives G(cm(box w)))(S:derives G(pos X P w N E k n x f(o 10)t l))
 (A:derives G(orig X N E f arg T o))(H:derives G(shape true t))
 (R:derives G(root(prefixes X)(w 0)(w 1)U V c cv a i b j)):
 derives G(And(Eq t x)(And(Eq l(w 6))(And(Eq(o 3)i)(Eq(o 5)j)))).
Proof.
 pose (choices:=ArithmeticFusedOccurrenceCopyChoice.classify G(box w)k x(w 6)f(o 10)t l C (and_right _ _ _ (and_right _ _ _ S)) H).
 eapply or_elim;[exact choices|apply false_elim;eapply imp_elim;[apply under;exact(ArithmeticFusedSelectedQueryLambda.neutral G X N E f arg T o M A)|apply here]|].
 match goal with |-derives (?D::?K) _=>pose (hit:=here K D);pose(ty:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ A))));pose (gr:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ A))))) end.
 apply and_intro;[eapply and_left;do 2 eapply and_right;exact hit|apply and_intro;[do 3 eapply and_right;exact hit|]].
 eapply (named _ (obs X)(box w)N E k f(pi(o 0)(o 1)));[apply under;eapply and_left;exact M|apply under;exact C|eapply and_left;exact hit|apply under;exact ty|].
 intros J z v m src nd. pose proof(m _ (under _ _ _ (and_left _ _ _ S)))as state0;rewrite ArithmeticFusedSelectedContext.state_ren in state0.
 pose proof(m _ (under _ _ _ M))as mx;rewrite ArithmeticSelectedStampLeaves.ready_ren in mx.
 pose proof(m _ (under _ _ _ R))as root0;rewrite ArithmeticSelectedProductRoot.root_ren in root0.
 pose proof(m _ (under _ _ _ gr))as prices;rewrite ArithmeticRankedLookupInterfaces.grades_ren in prices.
 rewrite ArithmeticBinaryConstructors.binary_rename in src.
 pose (Y:=obs(ren z X));pose (len:=Add(rn z(w 0))(rn z k));pose(en:=and_left _ _ _ state0).
 assert(tt0:derives J(typed Y len(rn z E)(var v)(pi(rn z(o 0))(rn z(o 1))))) by
 (eapply ArithmeticFactTransport.transport;[|exact src];repeat first[split|exact tt|apply eq_reflexivity|exact en]).
 assert(gr0:derives J(grades Y len(rn z E)(rn z(o 0))(rn z(o 1))(rn z(o 2))(rn z(o 3))(rn z(o 4))(rn z(o 5)))).
 { apply and_intro;apply and_intro.
   - eapply ArithmeticFactTransport.transport;[|eapply and_left;eapply and_left;exact prices];repeat first[split|exact tt|apply eq_reflexivity|exact en].
   - exact(and_right _ _ _ (and_left _ _ _ prices)).
   - eapply ArithmeticFactTransport.transport;[|eapply and_left;eapply and_right;exact prices];repeat first[split|exact tt|apply eq_reflexivity|apply successor;exact en].
   - exact(and_right _ _ _ (and_right _ _ _ prices)). }
 eapply ArithmeticSelectedProductPrefix.matches;[field mx|exact root0|eapply and_left;do 2 eapply and_right;exact state0|exact tt0|exact nd|exact gr0].
Qed.
End ArithmeticFusedSelectedContextGrades.
Print Assumptions ArithmeticFusedSelectedContextGrades.at_copy.
