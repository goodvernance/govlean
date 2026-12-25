import GovLean.US.DE.DGCL.Documents

/-!
# Comparing a charter, bylaws and the statute: tests

First the litigated cases, reduced to the clause in dispute. Then one test for each topic and each exception.
-/

namespace GovLean.Tests
open US.DE

def majorityOfAll : VoteStandard := .ofOutstanding .majority
def twoThirdsOfAll : VoteStandard := .ofOutstanding (.atLeast 2 3)

/-- A plain pair that agrees: yearly elections, removal by a majority of all the votes, with or without cause. -/
def plainCharter : Document :=
  { yearly := some true, removal := { vote := some majorityOfAll, withoutCause := some true }, boardAmends := some true }
def plainBylaws : Document := { plainCharter with special := { board := some true, chair := some true } }

example : check documentRules { charter := some plainCharter, bylaws := plainBylaws } = .valid := by decide
/-- Two silent documents leave the statute in place. -/
example : check documentRules { charter := some {}, bylaws := {} } = .valid := by decide
/-- An unread charter is a question, never a breach. -/
example : check documentRules { charter := none, bylaws := plainBylaws } = .deferToCounsel ["109b.lawful", "109b.charter"] := by decide

/-! ## Litigated clauses -/

/-- *In re VAALCO Energy* (Del. Ch. Dec. 21, 2015): directors elected yearly, removable only for cause under both documents. -/
def vaalco : Documents :=
  let forCause : RemovalClause := { withoutCause := some false }
  { charter := some { yearly := some true, removal := forCause }, bylaws := { yearly := some true, removal := forCause } }
example : check documentRules vaalco = .defective ["102b1.lawful", "109b.lawful"] := by decide
/-- The same clause is lawful with a classified board. -/
example : check documentRules { charter := some { yearly := some false, removal := { withoutCause := some false } }, bylaws := {} } =
  .valid := by decide
/-- When neither document speaks of classes, there are none. -/
example : check documentRules { charter := some { removal := { withoutCause := some false } }, bylaws := {} } =
  .defective ["102b1.lawful"] := by decide
example : check documentRules { charter := some {}, bylaws := { removal := { withoutCause := some false } } } =
  .defective ["109b.lawful"] := by decide
/-- The question stays open if the charter was not read, or if the bylaws speak of classes and nobody could tell what they say. -/
example : check documentRules { charter := none, bylaws := { removal := { withoutCause := some false } } } =
  .deferToCounsel ["109b.lawful", "109b.charter"] := by decide
example : check documentRules { charter := some { removal := { withoutCause := some false } }, bylaws := { unclear := [.yearly] } } =
  .deferToCounsel ["102b1.lawful", "109b.lawful", "109b.charter"] := by decide

/-- *Frechter v. Zier* (Del. Ch. Jan. 24, 2017): only the bylaws ask for two thirds to remove a director. -/
def zier : Documents :=
  { charter := some { yearly := some true }, bylaws := { removal := { vote := some twoThirdsOfAll, withoutCause := some true } } }
example : check documentRules zier = .defective ["109b.lawful"] := by decide
example : check documentRules { zier with charter := some { yearly := some true, removal := { vote := some twoThirdsOfAll } } } =
  .valid := by decide
/-- The scenario found: 501 votes of 1,000 remove a director by statute, not by these bylaws. -/
example : (zier.conflicts.map fun (hi, x, lo, q) => (hi, x, lo, q)) =
  [("statute", true, "bylaws", .removed true ⟨1000, 501, 99, 0⟩)] := by decide

/-- *Datapoint v. Plaza Securities* (Del. 1985) concerned bylaws that held up action by consent. Banning it takes the charter (§228(a)). -/
def bylawBansConsent : Documents := { charter := some {}, bylaws := { consent := some false } }
example : check documentRules bylawBansConsent = .defective ["109b.lawful"] := by decide
example : check documentRules { bylawBansConsent with charter := some { consent := some false } } = .valid := by decide

/-- *Lions Gate v. Image Entertainment* (Del. Ch. 2006): the board cannot change the bylaws unless the charter says so. -/
example : check documentRules { charter := some {}, bylaws := { boardAmends := some true } } = .defective ["109b.lawful"] := by decide

/-! ## Charter against bylaws -/

/-- The charter counts all the votes, the bylaws those present. With 600 present, 301 remove under the bylaws only. -/
def twoBases : Documents :=
  { charter := some plainCharter
    bylaws := { plainBylaws with removal := { vote := some (.ofPresent .majority), withoutCause := some true } } }
example : check documentRules twoBases = .defective ["109b.lawful", "109b.charter"] := by decide
example : ("charter", false, "bylaws", Question.removed true ⟨1000, 301, 299, 0⟩) ∈ twoBases.conflicts := by decide

/-- With or without cause in one, only for cause in the other. -/
example : check documentRules { charter := some plainCharter, bylaws := { removal := { withoutCause := some false } } } =
  .defective ["109b.lawful", "109b.charter"] := by decide
/-- The same when neither states a vote, whatever the board. -/
example : check [charterRule] { charter := some { removal := { withoutCause := some true } }, bylaws := { removal := { withoutCause := some false } } } =
  .defective ["109b.charter"] := by decide
/-- Bylaws cannot open a classified board to removal without cause (§141(k)(1)); the charter can. No vote is stated here either. -/
def openedByBylaws : Documents := { charter := some { yearly := some false }, bylaws := { removal := { withoutCause := some true } } }
example : check documentRules openedByBylaws = .defective ["109b.lawful"] := by decide
example : check documentRules { openedByBylaws with charter := some { yearly := some false, removal := { withoutCause := some true } } } =
  .valid := by decide
example : check documentRules { openedByBylaws with charter := some { yearly := some false, unclear := [.removal] } } =
  .deferToCounsel ["102b1.lawful", "109b.lawful", "109b.charter"] := by decide
example : check documentRules { openedByBylaws with charter := some {} } = .valid := by decide
/-- "Only for cause" with yearly elections, put as the plain question. -/
example : Documents.conflicts { charter := some { yearly := some true }, bylaws := { removal := { withoutCause := some false } } } =
  [("statute", true, "bylaws", .withoutCause)] := by decide
example : Documents.conflicts { charter := none, bylaws := { yearly := some true, removal := { withoutCause := some false } } } =
  [("statute", true, "bylaws", .withoutCause)] := by decide
/-- Present and cast differ only when someone abstains. -/
example : (Documents.charterVsBylaws { charter := some { stockholdersAmend := some (.ofPresent .majority) }
                                       bylaws := { stockholdersAmend := some (.ofCast .majority) } }) ≠ [] := by decide
/-- Fractions that differ by less than one vote in 1,000 show at more votes. -/
example : check [charterRule] { charter := some { stockholdersAmend := some (.ofOutstanding (.atLeast 2 3)) }
                                bylaws := { stockholdersAmend := some (.ofOutstanding (.atLeast 6667 10000)) } } =
  .defective ["109b.charter"] := by decide

example : check [charterRule] { charter := some { yearly := some false }, bylaws := { yearly := some true } } =
  .defective ["109b.charter"] := by decide
example : check [charterRule] { charter := some { consent := some false }, bylaws := { consent := some true } } =
  .defective ["109b.charter"] := by decide
example : check [charterRule] { charter := some { stockholdersFill := some false }, bylaws := { stockholdersFill := some true } } =
  .defective ["109b.charter"] := by decide
example : check [charterRule] { charter := some { boardAmends := some false }, bylaws := { boardAmends := some true } } =
  .defective ["109b.charter"] := by decide

/-- Holders of a tenth may call a meeting under the bylaws; the charter reserves it to the board. -/
def tenthCalls : Documents :=
  { charter := some { special := { board := some true, holders := some .never } }
    bylaws := { special := { board := some true, holders := some (.atLeast (.atLeast 1 10)) } } }
example : check documentRules tenthCalls = .defective ["109b.charter"] := by decide
example : tenthCalls.conflicts = [("charter", false, "bylaws", .special (.holders 100 1000))] := by decide
example : check [charterRule] { charter := some { special := { chair := some false } }, bylaws := { special := { chair := some true } } } =
  .defective ["109b.charter"] := by decide
example : check [charterRule] { charter := some { special := { ceo := some false } }, bylaws := { special := { ceo := some true } } } =
  .defective ["109b.charter"] := by decide
example : check [charterRule] { charter := some { special := { president := some false } }, bylaws := { special := { president := some true } } } =
  .defective ["109b.charter"] := by decide

/-! ## Clauses that give way -/

/-- "Unless the certificate provides otherwise": the same clause no longer contradicts the charter. -/
example : check documentRules { tenthCalls with bylaws := { tenthCalls.bylaws with yieldsToCharter := [.special] } } = .valid := by decide
/-- Giving way to the charter does not save a clause from the statute. -/
example : check documentRules { zier with bylaws := { zier.bylaws with yieldsToCharter := [.removal] } } =
  .defective ["109b.lawful"] := by decide
/-- "Except as required by law" does. -/
example : check documentRules { zier with bylaws := { zier.bylaws with yieldsToLaw := [.removal] } } = .valid := by decide
/-- ... but only for the clause that says so, and not against the charter. -/
example : check documentRules { zier with bylaws := { zier.bylaws with yieldsToLaw := [.consent] } } =
  .defective ["109b.lawful"] := by decide
example : check documentRules { tenthCalls with bylaws := { tenthCalls.bylaws with yieldsToLaw := [.special] } } =
  .defective ["109b.charter"] := by decide

/-- A charter clause that gives way to the law is not held against it either. -/
example : check documentRules { charter := some { yearly := some true, removal := { withoutCause := some false }, yieldsToLaw := [.removal] }, bylaws := {} } =
  .valid := by decide

/-! The words save the clause, but the difference is still reported, once and apart. -/
def yieldingTenth : Documents := { tenthCalls with bylaws := { tenthCalls.bylaws with yieldsToCharter := [.special] } }
example : yieldingTenth.conflicts = [] ∧ yieldingTenth.avoided = [("charter", false, "bylaws", .special (.holders 100 1000))] := by decide
example : tenthCalls.avoided = [] := by decide
example : Documents.avoided { charter := some { yearly := some true, removal := { withoutCause := some false }, yieldsToLaw := [.removal] }, bylaws := {} } =
  [("statute", true, "charter", .withoutCause)] := by decide

/-! ## Clauses nobody could settle

A charter that bans consents once the founder holds less than 40% is not a charter that is silent on consents. -/

def founderClause (t : Topic) (b : Document) : Documents := { charter := some { yearly := some true, unclear := [t] }, bylaws := b }
example : check documentRules (founderClause .consent { consent := some false }) =
  .deferToCounsel ["102b1.lawful", "109b.lawful", "109b.charter"] := by decide
example : check documentRules (founderClause .boardAmends { boardAmends := some true }) =
  .deferToCounsel ["102b1.lawful", "109b.lawful", "109b.charter"] := by decide
example : check documentRules (founderClause .removal { removal := { vote := some twoThirdsOfAll } }) =
  .deferToCounsel ["102b1.lawful", "109b.lawful", "109b.charter"] := by decide
/-- What no charter could allow stays a breach, whatever the unclear clause says. -/
example : check documentRules (founderClause .removal { removal := { vote := some (.ofPresent .majority) } }) =
  .defective ["109b.lawful"] := by decide
/-- An unclear clause on one topic excuses nothing on another. -/
example : check documentRules (founderClause .consent { boardAmends := some true }) = .defective ["109b.lawful"] := by decide
/-- The bylaws cannot say how the board is elected when the charter speaks of it and nobody could tell what it says. -/
example : check documentRules { charter := some { unclear := [.yearly] }, bylaws := { yearly := some true, removal := { withoutCause := some false } } } =
  .deferToCounsel ["102b1.lawful", "109b.lawful", "109b.charter"] := by decide
/-- An unclear clause of the bylaws is a question about the bylaws only. -/
example : check documentRules { charter := some plainCharter, bylaws := { unclear := [.special] } } =
  .deferToCounsel ["109b.lawful", "109b.charter"] := by decide

/-! ## What the statute itself answers -/

/-- Every vote in favor removes a director without cause if the whole board is elected yearly, and cannot if it is classified. -/
example : (statuteForCharter (some true)).says (.removed false ⟨1000, 1000, 0, 0⟩) = some true := by decide
example : (statuteForCharter (some false)).says (.removed false ⟨1000, 1000, 0, 0⟩) = none := by decide
example : (statuteForBylaws (some {}) (some false)).says (.removed false ⟨1000, 1000, 0, 0⟩) = some false := by decide
example : (statuteForBylaws (some { removal := { withoutCause := some true } }) (some false)).says (.removed false ⟨1000, 1000, 0, 0⟩) = none := by decide

/-! ## What a charter can and cannot do -/

/-- It can ask for four fifths, or even for every vote. -/
example : check documentRules { charter := some { yearly := some true, removal := { vote := some (.ofOutstanding (.atLeast 4 5)) } }, bylaws := {} } =
  .valid := by decide
example : check documentRules { charter := some { removal := { vote := some (.ofOutstanding (.atLeast 1 1)) } }, bylaws := {} } =
  .valid := by decide
/-- It cannot let fewer than a majority of all the votes remove a director. -/
example : check documentRules { charter := some { removal := { vote := some (.ofPresent .majority) } }, bylaws := {} } =
  .defective ["102b1.lawful"] := by decide
/-- It cannot take from the stockholders the power to change the bylaws (§109(a)), whatever vote it asks for. -/
example : check documentRules { charter := some { stockholdersAmend := some noVote }, bylaws := {} } = .defective ["102b1.lawful"] := by decide
example : check documentRules { charter := some { stockholdersAmend := some (.ofOutstanding (.atLeast 1 1)) }, bylaws := {} } = .valid := by decide
/-- Whether it can stop the board from calling a special meeting (§211(d)) is not settled. The bylaws cannot. -/
example : check documentRules { charter := some { special := { board := some false } }, bylaws := {} } = .deferToCounsel ["102b1.lawful"] := by decide
example : check documentRules { charter := some { special := { board := some false } }, bylaws := { special := { board := some false } } } =
  .deferToCounsel ["102b1.lawful"] := by decide
example : check documentRules { charter := some {}, bylaws := { special := { board := some false } } } = .defective ["109b.lawful"] := by decide
/-- With a classified board, removal without cause takes the charter (§141(k)(1)). -/
example : check documentRules { charter := some { yearly := some false }, bylaws := { removal := { vote := some majorityOfAll, withoutCause := some true } } } =
  .defective ["109b.lawful"] := by decide
example : check documentRules { charter := some { yearly := some false, removal := { vote := some majorityOfAll, withoutCause := some true } }
                                bylaws := { removal := { vote := some majorityOfAll, withoutCause := some true } } } = .valid := by decide
/-- With cumulative voting, a majority may not be enough to remove one director without cause (§141(k)(2)). -/
example : (Documents.statuteVsBylaws { charter := some { yearly := some true, cumulative := some true }
                                       bylaws := { removal := { vote := some twoThirdsOfAll, withoutCause := some true } } }).all
    (fun q => match q with | .removed cause _ => cause | _ => false) := by decide
example : check documentRules { charter := some { cumulative := some true }, bylaws := { removal := { vote := some majorityOfAll, withoutCause := some true } } } =
  .deferToCounsel ["109b.lawful"] := by decide
example : check documentRules { charter := some { cumulative := some true }
                                bylaws := { removal := { vote := some majorityOfAll, withoutCause := some true }, yieldsToLaw := [.removal] } } = .valid := by decide
/-- Only the charter can provide for cumulative voting (§214). -/
example : check documentRules { charter := some {}, bylaws := { cumulative := some true } } = .defective ["109b.lawful"] := by decide
example : check documentRules { charter := some {}, bylaws := { cumulative := some false } } = .valid := by decide
example : check documentRules { charter := some { cumulative := some true }, bylaws := { cumulative := some true } } = .valid := by decide
example : check documentRules { charter := some { cumulative := some true }, bylaws := { cumulative := some false } } = .defective ["109b.charter"] := by decide
example : check documentRules { charter := some { unclear := [.cumulative] }, bylaws := { cumulative := some true } } =
  .deferToCounsel ["102b1.lawful", "109b.lawful", "109b.charter"] := by decide
/-- Bylaws can divide the board into classes only from the start or by a vote of the stockholders (§141(d)). -/
example : check documentRules { charter := some {}, bylaws := { yearly := some false } } = .deferToCounsel ["141d.classes-by-holders"] := by decide
example : check documentRules { charter := some {}, bylaws := { yearly := some false }, classesByHolders := some false } =
  .defective ["141d.classes-by-holders"] := by decide
example : check documentRules { charter := some {}, bylaws := { yearly := some false }, classesByHolders := some true } = .valid := by decide
example : check documentRules { charter := some { yearly := some false }, bylaws := { yearly := some false } } = .valid := by decide
/-- Nobody read the charter, or its clause on this is unclear: perhaps it divides the board itself. -/
example : (documentRules.filter (·.id = "141d.classes-by-holders")).map (·.eval { charter := none, bylaws := { yearly := some false }, classesByHolders := some false }) =
  [.gap] := by decide
example : (documentRules.filter (·.id = "141d.classes-by-holders")).map (·.eval
  { charter := some { unclear := [.yearly] }, bylaws := { yearly := some false }, classesByHolders := some false }) = [.gap] := by decide
/-- With 10,000 votes, 5,001 remove a director by law, and these bylaws ask for 5,005. -/
example : check documentRules { charter := some {}, bylaws := { removal := { vote := some (.ofOutstanding (.atLeast 5005 10000)) } } } =
  .defective ["109b.lawful"] := by decide
/-- The bylaws tell how the board is elected when the charter does not; the charter prevails when both do. -/
example : (Documents.mk (some {}) { yearly := some false } none).yearly = some false := by decide
example : (Documents.mk (some { yearly := some true }) { yearly := some false } none).yearly = some true := by decide

end GovLean.Tests
