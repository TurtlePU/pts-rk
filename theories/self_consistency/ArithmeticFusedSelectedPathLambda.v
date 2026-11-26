(** A function head that is already a lambda in the selected copy gets its
    canonical reading from the previous operand. Both components are those
    of the typed original occurrence, also below an arbitrary binder prefix. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticDigitBounds ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticTreeDeductions ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftProgram
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticHereditaryNormalSetup ArithmeticRankStampNodes ArithmeticTypedEnvironmentSyntax
 ArithmeticSelectedProductRoot ArithmeticOriginalApplicationOccurrences ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRouteAlternatives ArithmeticFusedOccurrenceCopySweepCode
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyRoot ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticFusedOccurrenceCopyShiftOrigin
 ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryCall ArithmeticFusedSelectedContext ArithmeticFusedSelectedContextGrades ArithmeticFusedSelectedPathStart
 ArithmeticOffsetGradeRecovery ArithmeticRankStampShiftSupply ArithmeticFusedSelectedPathSite ArithmeticFusedSelectedOffsetReading ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedPathLambda.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation lam:=(binary TLam). Local Abbreviation model:=ArithmeticRankedRedexCases.model_at. Local Abbreviation ent:=ArithmeticRankedRedexCases.entry.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation read:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation lang:=ArithmeticFusedOccurrenceCopyInterface.language. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation op:=ArithmeticFusedSelectedQueryCall.operand. Local Abbreviation funded:=ArithmeticFusedSelectedPathStart.funded.
Local Abbreviation root:=ArithmeticSelectedProductRoot.root. Local Abbreviation position:=ArithmeticFusedSelectedContext.position.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation table:=ArithmeticFusedSelectedPathSite.offset_table.
Local Abbreviation cond:=ArithmeticOffsetSubstitutionSetup.conditions. Local Abbreviation coh:=ArithmeticOffsetSubstitutionSetup.coherence.
Local Abbreviation off:=ArithmeticOffsetShiftCoherenceSetup.renamed. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Definition grades G p n t l i j v z (R:derives G(read p n t l i j))(I:derives G(Eq i v))(J:derives G(Eq j z)):derives G(read p n t l v z).
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch lang G true p t l n i j);[exact R|];intros K f s mv rooms side.
 rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren;eapply(ArithmeticFusedOccurrenceCopyInterface.pack _ _ _ _ _ _ _ s 0).
 - intros a hi;rewrite Nat.add_0_r;apply rooms;exact hi.
 - eapply ArithmeticFusedOccurrenceCopyInterface.change;[exact(mv _ I)|exact(mv _ J)|exact side].
Qed.
Definition register:=ArithmeticFusedSelectedOffsetReading.register_row.
Definition source_head G P v n t l g h d k u A b (M:derives G(cond P))(O:derives G(model v))(row:derives G(ent v d n t l g h))
 (sh:derives G(off(coh P)Zero k t u))(E:derives G(Eq u(lam A b))):derives G(shape true t).
Proof.
 pose(C:=ArithmeticOffsetSubstitutionSetup.coherence_conditions G P M);pose(m:=ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ C).
 assert(shifted:derives G(off(coh P)Zero k t(lam A b)))by
 (eapply ArithmeticFactTransport.transport;[|exact sh];repeat first[split|exact tt|apply eq_reflexivity|exact E]).
 eapply(ArithmeticFusedOccurrenceCopyShiftOrigin.at_node G v _ _ _ d n t l g h Zero k ArithmeticBinaryConstructors.LamNode A b _ O row m shifted).
 intros J f old s move tag _ raw _ _ _ _;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 eapply ArithmeticFusedOccurrenceCopyHead.shape_at;apply symmetry;exact raw.
Qed.
Theorem at_operator G X P w v p N E k n x fn arg T o t l U V c cv a i b j d h cap g flag A body Z
 (M:derives G(ready X))(C:derives G(cm(box w)))(fund:derives G(funded X P w))(O:derives G(op v d(w 3)w h))
 (pos:derives G(position X P w N E k n x fn(o 10)t l))(source:derives G(orig X N E fn arg T o))
 (decl:derives G(root(prefixes X)(w 0)(w 1)U V c cv a i b j))
 (prior:derives G(Imp(shape true(w 5))(read v(w 3)(w 5)(w 6)i j)))
 (here0:derives G(model p))(now:derives G(ent p cap n t l g flag))(raw:derives G(Eq t(lam A body)))
 (Z0:derives G(model(table v P Z))):derives G(read p n t l(o 3)(o 5)).
Proof.
 pose(pair:=ArithmeticFusedSelectedContextGrades.at_copy G X P w N E k n x fn arg T o t l U V c cv a i b j M C pos source
   (ArithmeticFusedOccurrenceCopyHead.shape_at G true t A body raw)decl).
 pose(st:=and_left _ _ _ pos);pose(sh:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st))).
 pose(eq:=and_left _ _ _ pair);pose(label:=and_left _ _ _ (and_right _ _ _ pair)).
 pose(was:=source_head G P v(w 3)(w 5)(w 6)(w 7)h d k x A body (and_left _ _ _ fund)(and_left _ _ _ O)(and_right _ _ _ O)sh
  (transitivity _ _ _ _ (symmetry _ _ _ eq)raw)).
 pose(old:=imp_elim _ _ _ prior was).
 assert(amt:derives G(Le k(ArithmeticOffsetSubstitutionSetup.source_bound P))).
 { eapply transitive;[|exact(and_left _ _ _ (and_right _ _ _ fund))].
   eapply transitive;[|exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ source))))].
   eapply right_equality;[apply symmetry;exact(and_left _ _ _ st)|apply ArithmeticDigitBounds.extend_left]. }
 pose(offset:=ArithmeticFusedSelectedOffsetReading.offset G P v Z(w 3)(w 5)(w 6)i j Zero k x(and_left _ _ _ fund)
   (and_left _ _ _ O)Z0 amt(zero _ _)(and_right _ _ _ (and_right _ _ _ fund))sh old).
 pose(hit:=ArithmeticFusedOccurrenceCopyInterfaceUse.point G(table v P Z)(Add(w 3)k)x(w 6)t l i j eq label offset).
 eapply grades;[eapply(register _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z0 here0 hit now raw)|apply symmetry;eapply and_left;do 2 eapply and_right;exact pair|apply symmetry;do 3 eapply and_right;exact pair].
Qed.
Theorem at_shaped G X P w v p N E k n x fn arg T o t l U V c cv a i b j d h cap g flag Z
 (M:derives G(ready X))(C:derives G(cm(box w)))(fund:derives G(funded X P w))(O:derives G(op v d(w 3)w h))
 (pos:derives G(position X P w N E k n x fn(o 10)t l))(source:derives G(orig X N E fn arg T o))
 (decl:derives G(root(prefixes X)(w 0)(w 1)U V c cv a i b j))
 (prior:derives G(Imp(shape true(w 5))(read v(w 3)(w 5)(w 6)i j)))
 (here0:derives G(model p))(now:derives G(ent p cap n t l g flag))(raw:derives G(shape true t))
 (Z0:derives G(model(table v P Z))):derives G(read p n t l(o 3)(o 5)).
Proof.
 unfold shape in raw;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact raw];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 pose(f:=fun i=>2+i);pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G t(ArithmeticFusedOccurrenceCopyHead.point true(ArithmeticClauseFormula.up 2 t)(Var 1)(Var 0))).
 match goal with |-derives ?K _=>pose(Y:=ren f X);pose(q:=rr f w);
  eapply(at_operator K Y(ArithmeticOffsetSubstitutionSetup.rename_parameters f P)q(rr f v)(rr f p)
   (rn f N)(rn f E)(rn f k)(rn f n)(rn f x)(rn f fn)(rn f arg)(rn f T)(rr f o)(rn f t)(rn f l)(rn f U)(rn f V)(rn f c)(rn f cv)(rn f a)(rn f i)(rn f b)(rn f j)(rn f d)(rn f h)(rn f cap)(rn f g)(rn f flag)(Var 1)(Var 0)(rn f Z))end.
 - pose proof(m _ M)as e;rewrite ArithmeticSelectedStampLeaves.ready_ren in e;exact e.
 - pose proof(m _ C)as e;rewrite ArithmeticOccurrenceCopyDescent.models_ren in e;exact e.
 - pose proof(m _ fund)as e;rewrite ArithmeticFusedSelectedPathStart.funded_ren in e;exact e.
 - pose proof(m _ O)as e;rewrite ArithmeticFusedSelectedQueryCall.operand_ren in e;exact e.
 - pose proof(m _ pos)as e;rewrite ArithmeticFusedSelectedContext.position_ren in e;exact e.
 - pose proof(m _ source)as e;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren in e;exact e.
 - pose proof(m _ decl)as e;rewrite ArithmeticSelectedProductRoot.root_ren in e;exact e.
 - pose proof(m _ prior)as e;cbn [rename_formula]in e;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren,ArithmeticFusedOccurrenceCopyInterface.reading_ren in e;exact e.
 - exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ m here0).
 - pose proof(m _ now)as e;unfold ent in e;rewrite ArithmeticRankedRedexProgram.fact_rename in e;exact e.
 - apply here.
 - pose proof(m _ Z0)as e;unfold model,table,ArithmeticFusedSelectedPathSite.offset_table,ArithmeticOffsetGradeRecovery.table in e|-*;cbn beta in e|-*;
   rewrite ArithmeticRankedRedexProgram.model_rename,ArithmeticRankStampShiftSupply.size_rename in e;exact e.
Qed.
End ArithmeticFusedSelectedPathLambda.
Print Assumptions ArithmeticFusedSelectedPathLambda.at_shaped.
