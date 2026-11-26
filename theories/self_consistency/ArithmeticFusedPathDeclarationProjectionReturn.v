(** An application whose codomain is the lift of its domain has
    exactly the argument's classifier. A product request at that
    application can therefore follow the actual indexed argument,
    even when the marked substitution has created redexes inside it. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticBinaryConstructors ArithmeticFusedZeroHead ArithmeticShiftCancellation ArithmeticFactTransport ArithmeticDevelopedNormalDigit ArithmeticProjectedClassifierHistory ArithmeticTypedSourceTransfer ArithmeticOriginalApplicationOccurrences
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedIndexedLookup ArithmeticFusedSelectedIndexedPath
 ArithmeticFusedSelectedIndexedTable ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQuerySource ArithmeticOccurrenceCopyDescent ArithmeticRankedLookupInterfaces ArithmeticRankedRedexProgram
 ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyHead ArithmeticFusedSelectedOperandLookup
 ArithmeticRankedCompactRows ArithmeticRankedRedexCases ArithmeticUniformRankedNodes.
Module ArithmeticFusedPathDeclarationProjectionReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation rn:=rename_term. Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation raw Q op xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))op xs).
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation path:=ArithmeticFusedSelectedIndexedPath.resources. Local Abbreviation occ:=ArithmeticFusedSelectedIndexedQuery.occurrence.
Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation book:=ArithmeticFusedSelectedIndexedTable.book.
Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation Q0:=ArithmeticFusedSelectedOperandLookup.motive.
Local Abbreviation key:=(ArithmeticFusedOccurrenceCopyRequests.key(ArithmeticFusedOccurrenceCopyShiftQuery.motive Q0)true).
Local Abbreviation ent:=ArithmeticRankedRedexCases.entry. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Definition classified G X N E f x T o B R (mx:derives G(ready X))(at0:derives G(orig X N E f x T o))
 (mr:derives G(model B R(Succ B)))(lift:derives G(fact R(Succ B)Shift[Zero;o 0;o 1])):derives G(Eq(o 0)T).
Proof.
 pose(Q:=obs X);pose(mq:=and_left _ _ _ mx);pose(source:=and_left _ _ _ (and_right _ _ _ at0)).
 assert(sub:derives G(raw Q Substitute[Zero;x;o 1;o 6]))by(eapply and_left;do 7 eapply and_right;exact source).
 assert(rd:derives G(read Q N(o 6)(o 7)T))by(eapply and_left;do 8 eapply and_right;exact source).
 pose(same:=ArithmeticShiftCancellation.cross_model G B R(syntax_bound Q)(syntax_table Q)Zero x(o 0)(o 1)(o 6)mr(original_model _ _ mq)lift sub).
 assert(read0:derives G(read Q N(o 0)(o 7)T))by(eapply ArithmeticFactTransport.transport;[|exact rd];eqs).
 assert(t0:derives G(ty Q N E x(o 0)))by(eapply and_left;eapply and_right;exact source).
 eapply(ArithmeticProjectedClassifierHistory.origin G Q N E x(o 0));[apply and_intro;[exact(original_model _ _ mq)|exact(normal_model _ _ mq)]|exact t0|];intros J g K m mk normal.
 pose proof(m _ read0)as rr;rewrite ArithmeticTypedSourcePackets.read_rename in rr. pose proof(m _ mq)as mm;rewrite conditions_rename in mm.
 exact(ArithmeticDevelopedNormalDigit.identity J K(rename_parameters g Q)(rn g N)(rn g(o 0))(rn g(o 7))(rn g T)mk mm normal rr).
Qed.
Definition copied G X Z P w p N E b c n u f x A B o fn arg fl rl j B0 R a i z k
 (mx:derives G(ready X))(mc:derives G(cm(box w)))(paid:derives G(path X w))(M:derives G(book X Z P w(p 29)))(lim:p 30=cap X w)
 (orig0:derives G(orig X N E f x(pi A B)o))(rl0:derives G(row X Z N E x(o 0)(o 12)))
 (h:derives G(occ X P w N E b c n u(app f x)(stamp(o 5)(o 10)(o 12))(app fn arg)(stamp j fl rl)))
 (pair:derives G(grades(obs X)N E A B a i z k))(mr:derives G(model B0 R(Succ B0)))(lift:derives G(fact R(Succ B0)Shift[Zero;o 0;o 1])):
 derives G(ArithmeticFusedSelectedQuery.cell p Zero n arg rl i k).
Proof.
 pose(e:=classified _ _ _ _ _ _ _ _ _ _ mx orig0 mr lift).
 pose(hd:=and_left _ _ _ orig0). pose(ty0:=and_left _ _ _ (and_right _ _ _ hd)). pose(arg0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ hd)))).
 pose(ch:=ArithmeticFusedSelectedIndexedPath.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mx mc paid ty0 h).
 eapply(ArithmeticFusedSelectedIndexedLookup.at_node G X Z P w p N E b c n u x(o 12)arg rl A B a i z k M lim(and_right _ _ _ ch));[| |exact pair| |].
 - eapply ArithmeticFactTransport.transport;[|exact rl0];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact arg0];eqs.
 - exact(ArithmeticFusedZeroHead.second G(obs X)ArithmeticBinaryConstructors.AppNode N f x(and_left _ _ _ mx)(and_left _ _ _ hd)).
 - pose(kids:=and_right _ _ _ (and_right _ _ _ orig0));pose(child:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ kids))).
   exact(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ child))).
Qed.
Theorem neutral G X Z P w p N E b c n u f x A B o fn arg fl rl j B0 R a i z k d g hflag
 (mx:derives G(ready X))(mc:derives G(cm(box w)))(paid:derives G(path X w))(M:derives G(book X Z P w(p 29)))(lim:p 30=cap X w)
 (orig0:derives G(orig X N E f x(pi A B)o))(rl0:derives G(row X Z N E x(o 0)(o 12)))
 (h:derives G(occ X P w N E b c n u(app f x)(stamp(o 5)(o 10)(o 12))(app fn arg)(stamp j fl rl)))
 (pair:derives G(grades(obs X)N E A B a i z k))(mr:derives G(model B0 R(Succ B0)))(lift:derives G(fact R(Succ B0)Shift[Zero;o 0;o 1]))
 (rr:derives G(ent(pars p)d n arg rl g hflag))(nt:derives G(Not(shape true arg))):derives G(key p n arg rl i k).
Proof.
 pose(field:=fun q=>ArithmeticRankedCompactRows.field _ _ _ _ _ _ _ _ q rr).
 eapply ArithmeticFusedOccurrenceCopyShiftQuery.source;[exact(field 1)|exact(field 2)|exact(field 3)|].
 eapply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral;[apply or_left|exact nt].
 exact(copied _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mx mc paid M lim orig0 rl0 h pair mr lift).
Qed.
End ArithmeticFusedPathDeclarationProjectionReturn.
Print Assumptions ArithmeticFusedPathDeclarationProjectionReturn.neutral.
