(** Physical pricing at the head of a retained source spine. In the only
    remaining branch the declared variable is exactly the captured index,
    and its physical image is the effective operand extended by applications. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticLiftedPassStorage ArithmeticLiftedPassRows ArithmeticRankedCompactRows ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticParallelHistorySortAgreement ArithmeticOccurrenceCopyDescent ArithmeticPrefixVariableSyntax
 ArithmeticFusedOccurrenceCopySpinePrefix ArithmeticFusedOccurrenceCopySpinePrefixOperators ArithmeticFusedOccurrenceCopySpineDeclaration
 ArithmeticFusedOccurrenceCopyOperatorView ArithmeticFusedOccurrenceCopySpineDemand ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyRequests
 ArithmeticOffsetSubstitutionSetup ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpineCaller.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation var:=(unary TVar). Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation prefix:=ArithmeticFusedOccurrenceCopySpinePrefix.prefix. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation carrier:=ArithmeticFusedOccurrenceCopySpineDemand.carrier. Local Abbreviation eligible:=ArithmeticFusedOccurrenceCopySpineDemand.eligible. Local Abbreviation view:=ArithmeticFusedOccurrenceCopyOperatorView.cell.
Local Abbreviation found:=ArithmeticFusedOccurrenceCopySpineDeclaration.found. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation src X op xs:=(raw(syntax_table(obs X))(Succ(syntax_bound(obs X)))op xs).
Local Abbreviation grant:=ArithmeticFusedOccurrenceCopySpineDemand.motive. Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key.
Definition captured X n D p (cb w:fs)c T:=
 And(prefix(carrier p)(var c)(w 5))(And(src X Natural[c;w 1])(And(Le(Succ(w 1))n)(And(src X Lookup[D;w 1;T])
 (And(raw(cb 1)(Succ(cb 0))Natural[c;w 1])(And(Le(w 2)(carrier p))(prefix(carrier p)(w 2)(w 7))))))).
Definition price Q p(w:fs)i j:=key(fixed(grant Q))true p(w 0)(w 7)(w 8)i j.
Definition cases G X n D p cb P s r old d w c i T (V:view G p cb P s r old d w)(M:derives G(ready X))
 (C:derives G(Le(var c)(carrier p)))(h:derives G(prefix(carrier p)(var c)(w 5)))(num:derives G(src X Natural[c;i]))
 (sc:derives G(Le(Succ i)n))(look:derives G(src X Lookup[D;i;T])):derives G(Or(eligible p(w 7))(captured X n D p cb w c T)).
Proof.
 destruct V as [F cm active lex cp prev now];pose(l:=ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 2 prev);pose(u:=ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 2 now).
 pose(candidate:=ArithmeticFusedOccurrenceCopySpinePrefixOperators.track G(carrier p)(cb 0)(cb 1)(w 1)(w 2)c(w 5)(w 7)(and_left _ _ _ cm)h C
 (transitive _ _ _ _ l(ArithmeticLiftedPassRows.rank_room G p))(transitive _ _ _ _ u(ArithmeticLiftedPassRows.rank_room G p))(and_left _ _ _ cp)).
 eapply or_elim;[exact candidate|apply or_left,here|apply or_right].
 match goal with |-derives (?H::?J) _=>set(K:=H::J);pose(hit:=and_left _ _ _ (here J H));pose(pre:=and_right _ _ _ (here J H))end.
 pose(eq:=ArithmeticParallelHistorySortAgreement.number K(syntax_bound(obs X))(syntax_table(obs X))(cb 0)(cb 1)c c i(w 1)
 (under _ _ _ (ArithmeticHereditaryNormalSetup.original_model G(obs X)(and_left _ _ _ M)))(under _ _ _ (and_left _ _ _ cm))(eq_reflexivity K c)(under _ _ _ num)hit).
 apply and_intro;[apply under;exact h|apply and_intro;[eapply ArithmeticFactTransport.transport;[|apply under;exact num];repeat first[split|apply eq_reflexivity|exact eq|exact tt]|apply and_intro]].
 - eapply left_equality;[apply successor;exact eq|apply under;exact sc].
 - apply and_intro;[eapply ArithmeticFactTransport.transport;[|apply under;exact look];repeat first[split|apply eq_reflexivity|exact eq|exact tt]|apply and_intro;[exact hit|exact pre]].
Defined.
Definition head_change G B t u z(E:derives G(Eq t u))(H:derives G(prefix B t z)):derives G(prefix B u z).
Proof. pose proof(eq_subst G t u(prefix(shift_term B)(Var 0)(shift_term z))E)as f;unfold inst in f;rewrite !ArithmeticFusedOccurrenceCopySpinePrefix.prefix_sub,!instantiate_shift_term in f;exact(f H). Defined.
Definition handled G Q X n D p cb w i j:=forall K g c T,ext G K g->derives K(captured(ren g X)(rn g n)(rn g D)(act g p)(act g cb)(act g w)c T)->derives K(price Q(act g p)(act g w)(rn g i)(rn g j)).
Theorem at_declaration G Q X n D p cb P s r old d w i j(V:view G p cb P s r old d w)(M:derives G(ready X))(orig:derives G(found X n D(carrier p)(w 5)))(next:handled G Q X n D p cb w i j):derives G(price Q p w i j).
Proof.
 eapply ArithmeticFusedOccurrenceCopySpineDeclaration.open_found;[exact orig|];intros J g v T mv got;pose(fst0:=ArithmeticFusedOccurrenceCopyOperatorView.lift _ _ _ _ _ _ _ _ _ J g mv V).
 pose proof(mv _ M)as measure;rewrite ArithmeticSelectedStampLeaves.ready_ren in measure;pose(decl:=and_right _ _ _ (and_right _ _ _ got)).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact decl];unfold raise,price,key;rewrite !ArithmeticRankedOccurrenceInduction.test_rename.
 set(z:=fun i=>2+i);match goal with |-derives (?A::?K) _=>set(K0:=A::K);pose(local:=here K A);pose(more:=ArithmeticSourceModelWitnesses.under_block 2 J (normal_bound(obs(ren g X))) A)end.
 pose(view0:=ArithmeticFusedOccurrenceCopyOperatorView.lift _ _ _ _ _ _ _ _ _ K0 z more fst0);pose proof(more _ measure)as m;rewrite ArithmeticSelectedStampLeaves.ready_ren in m.
 pose proof(more _ (and_left _ _ _ (and_right _ _ _ got)))as hdr;rewrite ArithmeticFusedOccurrenceCopySpinePrefix.prefix_ren in hdr.
 pose(eq:=and_left _ _ _ local);pose(nv:=and_left _ _ _ (and_right _ _ _ local));pose(sc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ local)));pose(lk:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ local))).
 pose(hi:=head_change _ _ _ _ _ eq hdr).
 pose(answer:=cases K0(ren z(ren g X))(rn z(rn g n))(rn z(rn g D))(act z(act g p))(act z(act g cb))(rp z(rp g P))(act z(act g s))(act z(act g r))old(rn z(rn g d))(act z(act g w))(Var 1)(Var 0)(rn z T)view0 m).
 unfold carrier in hi;rewrite !ArithmeticLiftedPassStorage.size_ren in hi.
 assert(bd:derives K0(Le(var(Var 1))(carrier(act z(act g p)))))by(eapply left_equality;[exact eq|pose proof(more _ (and_left _ _ _ got))as b;cbn [rename_formula]in b;unfold carrier in b;rewrite !ArithmeticLiftedPassStorage.size_ren in b;exact b]).
 pose(two:=answer bd hi nv sc lk).
 eapply or_elim;[exact two|eapply ArithmeticFusedOccurrenceCopySpineDemand.offer;[apply under;exact(ArithmeticFusedOccurrenceCopyOperatorView.current _ _ _ _ _ _ _ _ _ view0)|apply here]|].
 set(gg:=fun i=>z(g i));pose(composed:=ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ mv more).
 match goal with |-derives (?X0::?X1) _=>set(dest:=X0::X1);pose(both:=fun A(v0:derives G A)=>under _ X0 _(composed _ v0));pose(actual:=here X1 X0)end.
 assert(a:forall k,act z(act g p)k=act gg p k)by(intro k;exact(rename_term_comp (p k)z g)).
 assert(b:forall k,act z(act g cb)k=act gg cb k)by(intro k;exact(rename_term_comp(cb k)z g)).
 assert(c:forall k,act z(act g w)k=act gg w k)by(intro k;exact(rename_term_comp(w k)z g)).
 assert(joined:captured(ren z(ren g X))(rn z(rn g n))(rn z(rn g D))(act z(act g p))(act z(act g cb))(act z(act g w))(Var 1)(rn z T)=captured(ren gg X)(rn gg n)(rn gg D)(act gg p)(act gg cb)(act gg w)(Var 1)(rn z T)).
 { unfold captured,carrier,ArithmeticLiftedPassStorage.size,ArithmeticLiftedPassStorage.bound,ArithmeticUniformStampObservers.rank_size;repeat rewrite a;repeat rewrite b;repeat rewrite c;rewrite ren_comp,!rename_term_comp;reflexivity. }
 assert(data:derives dest(captured(ren gg X)(rn gg n)(rn gg D)(act gg p)(act gg cb)(act gg w)(Var 1)(rn z T)))by(rewrite <-joined;apply here).
 pose(q:=next dest gg(Var 1)(rn z T)both data);unfold price,key in q;rewrite(ArithmeticRankedOccurrenceInduction.test_ext _ _ _ _ _ _ _ _ _ a);repeat rewrite rename_term_comp;exact q.
Qed.
End ArithmeticFusedOccurrenceCopySpineCaller.
Print Assumptions ArithmeticFusedOccurrenceCopySpineCaller.at_declaration.
