(** Locate the first application of the captured operand on the rooted
    physical copy. A surviving variable on the original operator spine
    instead certifies the entire current operator as inert. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticCallBounds ArithmeticBinaryConstructors
 ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedStampViews ArithmeticPrefixVariableSyntax
 ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedApplication ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticOccurrenceCopyDescent
 ArithmeticFusedOccurrenceCopySpineDeclaration ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineGenerated ArithmeticFusedOccurrenceCopySpineTerminal
 ArithmeticFusedOccurrenceCopySpineFrame ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticFusedOccurrenceCopySpineFold ArithmeticFusedOccurrenceCopySpineLocation
 ArithmeticFusedOccurrenceCopyAddress ArithmeticFusedOccurrenceCopyPosition ArithmeticFusedOccurrenceCopyPositionTrack ArithmeticFusedOccurrenceCopyRooted
 ArithmeticFusedOccurrenceCopyRootedChildren ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpineLocate.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation label:=ArithmeticFusedSelectedApplication.label.
Local Abbreviation node:=ArithmeticFusedOccurrenceCopySpineFold.node. Local Abbreviation box:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.box.
Local Abbreviation pos:=ArithmeticFusedOccurrenceCopySpineLocation.at_node. Local Abbreviation target:=ArithmeticFusedOccurrenceCopySpineLocation.target.
Local Abbreviation line:=ArithmeticFusedOccurrenceCopySpineLocation.line. Local Abbreviation loc:=ArithmeticFusedOccurrenceCopySpineLocation.motive.
Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test. Local Abbreviation decl:=ArithmeticFusedOccurrenceCopySpineDeclaration.decl.
Local Abbreviation selected:=ArithmeticFusedOccurrenceCopySpineTerminal.selected. Local Abbreviation atom:=ArithmeticFusedOccurrenceCopySpineTerminal.atom. Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert.
Local Abbreviation model:=ArithmeticFusedOccurrenceCopyPosition.model. Local Abbreviation size:=ArithmeticFusedOccurrenceCopyPosition.size.
Local Abbreviation fst0:=ArithmeticFusedOccurrenceCopyAddress.first. Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation table:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row.
Definition roots(e:fs)i:=e(12+i).
Record resources G(e:fs):=Resources{
 chart:derives G(model(size(e 10))(e 11));rooms:forall i,i<4->derives G(Le(roots e i)(e 10));priced:derives G(Le(e 10)(e 16))
}.
Definition transfer G e J g z(mv:ext G J g)(ez:forall i,z i=rn g(e i))(h:resources G e):resources J z.
Proof. destruct h as [m b d];constructor.
 - rewrite(ez 10),(ez 11);pose proof(mv _ m)as p;rewrite ArithmeticFusedOccurrenceCopyPosition.model_ren,ArithmeticFusedOccurrenceCopyRooted.size_ren in p;exact p.
 - intros i I;unfold roots;rewrite(ez (12+i)),(ez 10);exact(mv _(b i I)).
 - rewrite(ez 10),(ez 16);exact(mv _ d).
Defined.
Definition address_room G e b t l u a(r:resources G e)(p:derives G(pos e b t l u a)):derives G(Le b(e 10)).
Proof. eapply transitive;[eapply ArithmeticFusedOccurrenceCopyAddress.contained;eapply and_right;eapply and_left;exact p|exact(rooms _ _ r 0 ltac:(lia))]. Defined.
Definition output_room G e b t l u a(r:resources G e)(p:derives G(pos e b t l u a)):derives G(Le u(e 16)).
Proof. eapply transitive;[eapply and_left;do 2 eapply and_right;exact p|eapply transitive;[exact(rooms _ _ r 2 ltac:(lia))|exact(priced _ _ r)]]. Defined.
Definition down G e b f x j l m uf ux bl br(r:resources G e)(p:derives G(pos e b(app f x)(tag j l m)(app uf ux)(tag j bl br))):
 derives G(pos e(fst0 b)f l uf bl).
Proof. pose(s:=ArithmeticFusedOccurrenceCopyRootedChildren.fields(roots e)b(e 3)f x l m j Zero uf ux bl br j Zero).
 eapply(ArithmeticFusedOccurrenceCopyPositionTrack.descend G(e 11)(e 10)ArithmeticBinaryConstructors.AppNode false s);[exact(chart _ _ r)| |exact p].
 intros i I;do 4(destruct i as[|i];[apply(rooms _ _ r);lia|]);lia. Defined.
Definition from_atom G D u(h:derives G(atom u))(b:derives G(Le u D)):derives G(inert D u).
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact h];unfold raise;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren.
 match goal with |-derives (?E::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 1 G u E);pose(q:=here K E)end.
 eapply ArithmeticFusedOccurrenceCopySpineGenerated.change;[apply symmetry;exact q|eapply ArithmeticFusedOccurrenceCopySpineClosed.variable;eapply left_equality;[exact q|exact(m _ b)]].
Defined.
Definition captured G R X(e:fs):=forall J g z Y,ext G J g->(forall i,z i=rn g(e i))->Y=ren g X->forall f x T o uf ux bl br b,
 node J Y z f x T o uf ux bl br->derives J(decl Y(z 1)(z 2)f(pi(o 0)(o 1)))->
 derives J(selected Y(z 1)(z 2)(box z)(z 3)(z 4)(z 5)f(pi(o 0)(o 1))uf bl)->
 derives J(pos z b(app f x)(label o)(app uf ux)(tag(o 5)bl br))->derives J(test R z Zero Zero Zero Zero Zero Zero).
Lemma tag_ren j l m h:rn h(tag j l m)=tag(rn h j)(rn h l)(rn h m).
Proof. unfold tag;rewrite !ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Definition handlers G R X e(r:resources G e)(at_head:captured G R X e):ArithmeticFusedOccurrenceCopySpineFold.methods G(loc R)X e.
Proof.
 constructor.
 - intros J g z Y mv ez ey f x T o uf ux bl br frame declaration choice.
   apply ArithmeticFusedOccurrenceCopySpineLocation.introduce;intros K h b more bd position.
   rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedSelectedSpineSyntax.label_ren,tag_ren in position.
   unfold target;rewrite ArithmeticBinaryConstructors.binary_rename.
   pose(q:=rr h z);pose(gg:=fun i=>h(g i));pose(composed:=ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ mv more).
   assert(params:forall i,q i=rn gg(e i))by(intro i;unfold q,rr,gg;rewrite ez;apply rename_term_comp).
   assert(Y1:ren h Y=ren gg X)by(rewrite ey,ren_comp;reflexivity).
   pose(rr0:=transfer G e K gg q composed params r).
   pose(proom:=output_room _ q _ _ _ _ _ rr0 position).
   pose(fr:=ArithmeticFusedOccurrenceCopySpineFrame.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K h more frame).
   pose proof(more _ declaration)as decl0;unfold decl in decl0;rewrite ArithmeticPrefixVariableSyntax.entry_rename,ArithmeticBinaryConstructors.binary_rename in decl0.
   pose proof(more _ choice)as dich;unfold ArithmeticFusedOccurrenceCopySpineFold.endcase in dich;rewrite ArithmeticFusedOccurrenceCopySpineTerminal.outcome_ren,ArithmeticBinaryConstructors.binary_rename in dich.
   eapply or_elim;[exact dich|apply or_left;eapply ArithmeticFusedOccurrenceCopySpineClosed.application;[apply under;exact proom|]|apply or_right].
   + apply from_atom;[eapply and_left;apply here|apply under;eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact proom]].
   + match goal with |-derives (?H::?U) _=>pose(ex:=fun F(v:derives G F)=>under U H _ (composed _ v));pose(f1:=ArithmeticFusedOccurrenceCopySpineFold.weaken K H(ren h Y)q(rn h f)(rn h x)(rn h T)(rr h o)(rn h uf)(rn h ux)(rn h bl)(rn h br)fr)end.
     eapply(at_head _ gg q(ren h Y)ex params Y1 _ _ _ _ _ _ _ _ b f1);[apply under;exact decl0|apply here|apply under;exact position].
 - intros J g z Y mv ez ey f x T o uf ux bl br frame head0 inner.
   apply ArithmeticFusedOccurrenceCopySpineLocation.introduce;intros K h b more bd position.
   rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedSelectedSpineSyntax.label_ren,tag_ren in position.
   unfold target;rewrite ArithmeticBinaryConstructors.binary_rename.
   pose(q:=rr h z);pose(gg:=fun i=>h(g i));pose(composed:=ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ mv more).
   assert(params:forall i,q i=rn gg(e i))by(intro i;unfold q,rr,gg;rewrite ez;apply rename_term_comp).
   pose(rr0:=transfer G e K gg q composed params r);pose(proom:=output_room _ q _ _ _ _ _ rr0 position).
   pose(child:=down K q b(rn h f)(rn h x)(rn h(o 5))(rn h(o 10))(rn h(o 12))(rn h uf)(rn h ux)(rn h bl)(rn h br)rr0 position).
   change(derives J(line R z f(o 10)uf bl))in inner;pose proof(more _ inner)as ind;rewrite ArithmeticFusedOccurrenceCopySpineLocation.line_ren in ind.
   pose(old:=ArithmeticFusedOccurrenceCopySpineLocation.read K R q _ _ _ _ _ ind(address_room _ q _ _ _ _ _ rr0 child)child).
   eapply or_elim;[exact old|apply or_left;eapply ArithmeticFusedOccurrenceCopySpineClosed.application;[apply under;exact proom|apply here]|apply or_right,here].
Defined.
Theorem locate G R X e t T l u a b(r:resources G e)(M:derives G(ready X))(S:derives G(table X(e 0)))(C:derives G(cm(box e)))(answer:captured G R X e)
 (app0:derives G(ArithmeticFusedSelectedSpineSyntax.app_head t))(signed:derives G(row X(e 0)(e 1)(e 2)t T l))(copy:derives G(cp(box e)(e 3)(e 4)(e 5)t l u a))(at0:derives G(pos e b t l u a)):derives G(target R e u).
Proof. eapply ArithmeticFusedOccurrenceCopySpineLocation.read;[exact(ArithmeticFusedOccurrenceCopySpineFold.through G(loc R)X e t T l u a M S C(handlers G R X e r answer)app0 signed copy)|exact(address_room _ _ _ _ _ _ _ r at0)|exact at0]. Qed.
End ArithmeticFusedOccurrenceCopySpineLocate.
Print Assumptions ArithmeticFusedOccurrenceCopySpineLocate.locate.
