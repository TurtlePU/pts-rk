(** Initialize the all-depth chart on the actual paired copy, allocating
    the offset observer from the previous operand's original scope.
    The same initial stamp that occurs in the physical history is retained. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticCallSyntax ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram
 ArithmeticSelectedStampPrefixSupply ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticOffsetSubstitutionSetup ArithmeticBinaryConstructors ArithmeticOccurrenceCopyDescent
 ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryChildren ArithmeticFusedSelectedContext ArithmeticFusedSelectedPath ArithmeticFusedSelectedPathRows ArithmeticFusedSelectedPathTable
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedPathStart.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation fs:=(nat->term). Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation B:=ArithmeticFusedSelectedQuerySource.width. Local Abbreviation V:=ArithmeticFusedSelectedPath.capacity.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation typed:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation pos:=ArithmeticFusedSelectedContext.position. Local Abbreviation old:=ArithmeticFusedSelectedQueryChildren.inherited.
Local Abbreviation path:=ArithmeticFusedSelectedPath.reached. Local Abbreviation model:=ArithmeticFusedSelectedPath.model. Local Abbreviation book:=ArithmeticFusedSelectedPathTable.book.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact. Local Abbreviation rm:=ArithmeticCheckerFacts.model. Local Abbreviation cond:=ArithmeticOffsetSubstitutionSetup.conditions.
Local Abbreviation base:=ArithmeticOffsetSubstitutionSetup.source_bound. Local Abbreviation source:=ArithmeticOffsetSubstitutionSetup.source_table.
Definition locate(w:fs)t l Z j:=match j with 12=>t|13=>l|14=>Z|_=>w j end.
Definition funded X P w:=And(cond P)(And(Le(normal_bound(obs X))(base P))(raw(source P)(Succ(base P))Scope[w 3;w 5])).
Lemma funded_ren X P w f:rename_formula f(funded X P w)=funded(ren f X)(rp f P)(rr f w).
Proof. unfold funded;cbn [rename_formula];rewrite ArithmeticOffsetSubstitutionSetup.conditions_rename,ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Definition allocate G X w W R out (m:derives G(rm W R(Succ W)))(sc:derives G(raw R(Succ W)Scope[w 3;w 5]))
 (go:forall J f P,mv G J f->derives J(funded(ren f X)P(rr f w))->derives J(rename_formula f out)):derives G out.
Proof.
 eapply(ArithmeticSelectedStampPrefixSupply.offset G(Add(normal_bound(obs X))W)Zero out).
 intros J f F move room _ fine;pose(P:=ArithmeticTypingOffsetParameters.substitutions F);pose(c:=ArithmeticTypingOffsetModels.substitution_conditions J F fine).
 pose proof(ArithmeticTypingOffsetModels.source_input_bound J F fine)as fits;rewrite room in fits;cbn [rename_term]in fits.
 eapply(go J f P move);apply and_intro;[exact c|apply and_intro].
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact fits].
 - eapply(ArithmeticModelCarrier.original_fact J(rn f W)(base P)(rn f R)(source P)Scope _);
  [eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact fits]|pose proof(move _ m)as h;rewrite ArithmeticCheckerFacts.model_rename in h;exact h|
   eapply ArithmeticOffsetSubstitutionSetup.source_model;exact c|pose proof(move _ sc)as h;rewrite ArithmeticCheckerFacts.fact_rename in h;exact h].
Qed.
Definition prepared X P w t l u b:=And(funded X P w)(And(model(V(B X w))(w 14))
 (And(path(w 14)(V(B X w))(w 1)t l(w 1)Zero t l)(pos X P w(w 0)(w 1)Zero(w 3)(w 5)t l u b))).
Lemma rp_comp P f g:rp g(rp f P)=rp(fun i=>g(f i))P.
Proof. unfold rp;rewrite ArithmeticOffsetSubstitutionSetup.map_parameters_compose;apply ArithmeticOffsetSubstitutionSetup.map_parameters_ext;intro z;apply rename_term_comp. Qed.
Lemma width_ren X w f:rn f(V(B X w))=V(B(ren f X)(rr f w)).
Proof. unfold V,ArithmeticFusedSelectedPath.key;rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma prepared_ren X P w t l u b f:rename_formula f(prepared X P w t l u b)=prepared(ren f X)(rp f P)(rr f w)(rn f t)(rn f l)(rn f u)(rn f b).
Proof. unfold prepared;cbn [rename_formula];rewrite funded_ren,ArithmeticFusedSelectedPath.model_ren,ArithmeticFusedSelectedPath.reached_ren,ArithmeticFusedSelectedContext.position_ren,width_ren;reflexivity. Qed.
Definition create G X P w t l u b T out (F:derives G(funded X P w))(M:derives G(ready X))(ty:derives G(typed(obs X)(w 0)(w 1)t T))
 (root:derives G(old X w t T l u b))(cut:w 4=Zero)
 (go:forall J f q tab,mv G J f->q 12=rn f t->q 13=rn f l->(forall j,j<12->q j=rn f(w j))->
  derives J(prepared(ren f X)(rp f P)q(rn f t)(rn f l)(rn f u)(rn f b))->derives J(book(ren f X)(rp f P)q tab)->derives J(rename_formula f out)):derives G out.
Proof.
 assert(h:derives G(pos X P w(w 0)(w 1)Zero(w 3)(w 5)t l u b)).
 { apply and_intro;[eapply ArithmeticFusedSelectedContext.start;[exact M|eapply and_left;exact F|exact ty|do 2 eapply and_right;exact F]|].
   rewrite <-cut;eapply and_right;exact root. }
 pose(room:=ArithmeticFusedSelectedPathRows.from_position _ _ _ _ _ _ _ _ _ _ _ _ _ _ h ty).
 eapply ex_elim;[exact(ArithmeticFusedSelectedPath.fresh G(V(B X w)))|].
 match goal with |-derives (?A::?K) _=>pose(mv0:=ArithmeticSourceModelWitnesses.under_binder G A);pose(J:=A::K);pose proof(and_right _ _ _ (here K A))as mt end.
 pose(Y:=ren S X);pose(P0:=rp S P);pose(q:=locate(rr S w)(shift_term t)(shift_term l)(Var 0)).
 assert(e:derives J(model(V(B Y q))(q 14)))by(unfold shift_term in mt;rewrite width_ren in mt;exact mt).
 assert(paid:derives J(prepared Y P0 q(shift_term t)(shift_term l)(shift_term u)(shift_term b))).
 { apply and_intro;[pose proof(mv0 _ F)as ff;rewrite funded_ren in ff;exact ff|apply and_intro;[exact e|apply and_intro]].
   - eapply ArithmeticFusedSelectedPathRows.root;[exact e|].
     pose proof(mv0 _ room)as r0;exact r0.
   - pose proof(mv0 _ h)as p0;rewrite ArithmeticFusedSelectedContext.position_ren in p0;exact p0. }
 eapply ex_elim;[exact(ArithmeticFusedSelectedPathTable.fresh J Y P0 q)|].
 match goal with |-derives (?A::?K) _=>pose(mv1:=ArithmeticSourceModelWitnesses.under_binder J A);pose(K0:=A::K);pose proof(and_right _ _ _ (here K A))as chart end.
 pose(f:=fun i=>S(S i));unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply(go K0 f(rr S q)(Var 0)(ArithmeticSourceStageSelection.compose G J K0 S S mv0 mv1)).
 - unfold f,q,rr,shift_term;apply rename_term_comp.
 - unfold f,q,rr,shift_term;apply rename_term_comp.
 - intros i hi;unfold f,q,rr,locate;do 12(destruct i as [|i];[apply(rename_term_comp _ S S)|]);lia.
 - pose proof(mv1 _ paid)as keep;rewrite prepared_ren in keep.
   change(derives K0(prepared(ren S Y)(rp S P0)(rr S q)(rn S(shift_term t))(rn S(shift_term l))(rn S(shift_term u))(rn S(shift_term b))))in keep.
   unfold Y,P0,shift_term in keep;rewrite ren_comp,rp_comp,!rename_term_comp in keep;exact keep.
 - change(derives K0(book(ren S Y)(rp S P0)(rr S q)(Var 0)))in chart;unfold Y,P0 in chart;rewrite ren_comp,rp_comp in chart;exact chart.
Qed.
End ArithmeticFusedSelectedPathStart.
Print Assumptions ArithmeticFusedSelectedPathStart.allocate.
Print Assumptions ArithmeticFusedSelectedPathStart.create.
