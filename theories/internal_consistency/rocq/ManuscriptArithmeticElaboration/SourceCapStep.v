(** Combine the very same children's scope, cap and tagger deductions under
    one pair of bounded existential witnesses for each physical child. *)
From ManuscriptArithmeticElaboration Require Export SourceCapPacket.
From ManuscriptArithmeticDecoration Require Import SubjectTags TagPackets TagInductionRules RuleStorage Storage.
From PTSrk.SelfConsistency Require Import ArithmeticDigitSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation rn:=rename_term.
Local Abbreviation pkt:=SourceCapPacket.packet.
Local Abbreviation join:=SourceCapPacket.joined.

Definition siblings G e n k (a:nat->term):Type:=let ask n x:=derives G(pkt e n x) in match k with
 |sort_case|variable_case=>unit|product_case=>(ask n(a 7)*ask(Succ n)(a 8))%type
 |lambda_case=>(ask n(a 8)*ask(Succ n)(a 10))%type |application_case=>(ask n(a 7)*ask n(a 8))%type
 |conversion_case=>ask n(a 7) end.
Lemma two G e n c m d Z (left:derives G(pkt e n c))(right:derives G(pkt e m d))
 (use:forall J f,extends G J f->forall x h y j,derives J(join(acted f e)(rn f n)(rn f c)x h)->
 derives J(join(acted f e)(rn f m)(rn f d)y j)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(SourceCapPacket.open_packet _ _ _ _ _ left);intros J f mv x h p.
 pose proof(mv _ right)as r;rewrite SourceCapPacket.packet_ren in r.
 eapply(SourceCapPacket.open_packet _ _ _ _ _ r);intros K g more y j q.
 pose proof(more _ p)as l;rewrite SourceCapPacket.joined_ren in l.
 unfold SourceCapPacket.joined,acted in l,q;cbn beta in l,q;rewrite !rename_term_comp in l,q.
 rewrite ArithmeticDomainSyntax.rename_formula_comp. eapply(use K (fun i=>g(f i)) _ (rn g x)(rn g h)y j l q).
 Unshelve. intros F w;pose proof(more _ (mv _ w))as v;now rewrite ArithmeticDomainSyntax.rename_formula_comp in v.
Qed.
Local Ltac fields p:=constr:(and_left _ _ _ p).
Local Ltac ready p:=let f:=fields p in exact(LeafOccurrence.evidence_of _ _ _ _ _ _ (and_left _ _ _ f)).
Local Ltac scopes p:=let f:=fields p in exact(and_right _ _ _ f).
Local Ltac cap p:=exact(and_right _ _ _ p).
Local Ltac finish e k a x h y j n u v nums prev child capchild models bound depth:=
 let b:=constr:(TagInductionRules.decorate k a x h y j) in
 rewrite <-(TagInductionRules.same_node k a x h y j);
 apply (SourceCapPacket.seal _ e n _ (SubjectTags.data k b)(SubjectTags.marks k b));
 eapply(SourceCapRows.from_children _ _ _ _ _ _ _ _ n k b u v);
 [exact(and_left _ _ _ models)|exact(and_left _ _ _ (and_right _ _ _ models))|
 exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ models)))|
 exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ models))))|
 exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ models))))|
 rewrite TagInductionRules.same_node;exact bound|exact depth|prev|exact nums|child|capchild].
Theorem build G e n k a u v (models:derives G(SourceCapPacket.resources e))
 (root:derives G(Le(node k a)(e 7)))(depth:derives G(Le n(ceiling(e 0))))
 (N:PassScopes.numbers G(e 3)(e 4)n k a u v)(cs:siblings G e n k a):derives G(pkt e n(node k a)).
Proof.
 destruct k.
 1:finish e sort_case a Zero Zero Zero Zero n u v N ltac:(exact tt) ltac:(exact tt) ltac:(exact tt) models root depth.
 1:finish e variable_case a Zero Zero Zero Zero n u v N ltac:(exact tt) ltac:(exact tt) ltac:(exact tt) models root depth.
 1-3:destruct cs as [left right];eapply(two _ _ _ _ _ _ _ left right);intros J f mv x h y j one other.
 4:eapply(SourceCapPacket.open_packet _ _ _ _ _ cs);intros J f mv x h one.
 all:rewrite SourceCapPacket.packet_ren,TagInductionRules.node_ren;
 pose proof(mv _ models)as M;rewrite SourceCapPacket.resources_ren in M;
 pose proof(mv _ root)as B;cbn[rename_formula]in B;rewrite TagInductionRules.node_ren in B;
 pose proof(mv _ depth)as L;cbn[rename_formula]in L;rewrite TagPackets.ceiling_ren in L;
 pose proof(PassScopeStep.numbers_ren _ _ _ _ _ _ _ _ _ _ mv N)as nums.
 all:lazymatch goal with |-derives _(pkt ?ev ?d (node ?k ?reg))=>
 tryif is_var other then
 finish ev k reg x h y j d (rn f u)(rn f v) nums ltac:(split;first[ready one|ready other])
 ltac:(split;first[scopes one|scopes other]) ltac:(first[exact tt|cap other|split;[cap one|cap other]]) M B L
 else finish ev k reg x h Zero Zero d (rn f u)(rn f v) nums ltac:(ready one) ltac:(scopes one) ltac:(cap one) M B L
 end.
Qed.
Print Assumptions build.
