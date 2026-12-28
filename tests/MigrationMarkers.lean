import Noctium.Migration

open Noctium

private def oldVersion : Migration.PriorCell := {name := "version", ty := .uint 511}

private def newVersion : Migration.NextCell :=
  {name := "version", ty := .uint 65535, value := .cast (.uint 65535) (.uint 512 512)}

private def unchanged : Migration.NextCell :=
  {name := "count", ty := .uint 255, value := .ref "count"}

private def oneMarker : Migration := {
  name := "oneMarker"
  prior := [{name := "count", ty := .uint 255}, oldVersion]
  next := [unchanged, newVersion]
}

#guard Migration.marks oldVersion newVersion
#guard Migration.marks {name := "count", ty := .uint 65535} unchanged
#guard oneMarker.runsOnce
